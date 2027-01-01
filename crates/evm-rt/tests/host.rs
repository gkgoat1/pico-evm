use evm_rt::fixtures::fixture_root;
use evm_rt::keccak::{keccak, selector};
use evm_rt::merkle;
use evm_rt::precompiles::{self, PreResult};
use evm_rt::storage;
use evm_rt::word::{self, Word};

fn hex(s: &str) -> Vec<u8> {
    let mut out = vec![0u8; s.len() / 2];
    let n = word::hex_decode(s, &mut out).expect("hex");
    out.truncate(n);
    out
}

fn enc(bytes: &[u8]) -> String {
    word::hex_encode(bytes).as_str().to_string()
}

#[test]
fn keccak_vectors() {
    assert_eq!(
        enc(&keccak(b"")),
        "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
    );
    assert_eq!(
        enc(&keccak(b"abc")),
        "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"
    );
    assert_eq!(enc(&selector("inc()")), enc(&keccak(b"inc()")[..4]));
}

#[test]
fn word_add_sub() {
    let (s, c) = word::add(&Word::from_u64(2), &Word::from_u64(3));
    assert!(!c && s.as_u64() == Some(5));
    let (s, b) = word::sub(&Word::MAX, &Word::from_u64(1));
    assert!(!b);
    assert!(s.0[..31].iter().all(|x| *x == 0xff) && s.0[31] == 0xfe);
    let (s, b) = word::sub(&Word::ZERO, &Word::from_u64(1));
    assert!(b && s == Word::MAX);
}

#[test]
fn merkle_roundtrip_and_tamper() {
    let a = [1u8; 20];
    let b = [2u8; 20];
    let c = [3u8; 20];
    let items = [(a, &b"alpha"[..]), (c, &b"gamma"[..]), (b, &b"beta"[..])];
    let (root, proofs) = merkle::build(&items);
    for i in 0..3 {
        let mut buf = [0u8; 256];
        let n = proofs[i].encode(&mut buf).unwrap();
        assert!(merkle::verify(&root, &items[i].0, items[i].1, &buf[..n]));
        buf[n - 1] ^= 1;
        assert!(!merkle::verify(&root, &items[i].0, items[i].1, &buf[..n]));
    }
    // Different code under the same proof fails.
    let mut buf = [0u8; 256];
    let n = proofs[0].encode(&mut buf).unwrap();
    assert!(!merkle::verify(&root, &items[0].0, b"nope", &buf[..n]));
    let _ = fixture_root();
}

#[test]
fn seal_roundtrip() {
    let addr = [9u8; 20];
    let slot = [7u8; 32];
    let key = storage::map_key(&addr, &slot);
    let plain = [0x11u8; 32];
    let mut rec = [0u8; 80];
    let n = storage::seal(None, &key, &addr, &slot, &plain, &mut rec).unwrap();
    assert_eq!(rec[0], 0);
    assert_eq!(storage::open(None, &key, &addr, &slot, &rec[..n]).unwrap(), plain);

    let ek = [3u8; 32];
    let n = storage::seal(Some(&ek), &key, &addr, &slot, &plain, &mut rec).unwrap();
    assert_eq!(rec[0], 1);
    assert_ne!(&rec[13..45], &plain);
    assert_eq!(storage::open(Some(&ek), &key, &addr, &slot, &rec[..n]).unwrap(), plain);
    rec[20] ^= 0xff;
    assert!(storage::open(Some(&ek), &key, &addr, &slot, &rec[..n]).is_err());
}

fn run_pre(id: u8, input: &str, expected: &str) {
    let inp = hex(input);
    let exp = hex(expected);
    let mut out = vec![0u8; exp.len().max(128)];
    match precompiles::run(id, &inp, &mut out) {
        PreResult::Ok(n) => assert_eq!(&out[..n], exp.as_slice(), "id {id} len {n}"),
        PreResult::Fail => panic!("precompile {id} failed"),
    }
}

#[test]
fn precompile_vectors() {
    let ec: serde_json::Value = serde_json::from_str(include_str!("../testdata/ecRecover.json")).unwrap();
    for v in ec.as_array().unwrap() {
        let inp = v["Input"].as_str().unwrap();
        let exp = v["Expected"].as_str().unwrap();
        let bytes = hex(inp);
        let mut out = [0u8; 32];
        match precompiles::run(1, &bytes, &mut out) {
            PreResult::Ok(0) => assert!(exp.is_empty(), "{}", v["Name"]),
            PreResult::Ok(32) => assert_eq!(enc(&out), exp, "{}", v["Name"]),
            other => panic!("ecrecover {other:?}"),
        }
    }
    let add: serde_json::Value = serde_json::from_str(include_str!("../testdata/bn256Add.json")).unwrap();
    for v in add.as_array().unwrap() {
        run_pre(6, v["Input"].as_str().unwrap(), v["Expected"].as_str().unwrap());
    }
    let mul: serde_json::Value = serde_json::from_str(include_str!("../testdata/bn256ScalarMul.json")).unwrap();
    for v in mul.as_array().unwrap() {
        run_pre(7, v["Input"].as_str().unwrap(), v["Expected"].as_str().unwrap());
    }
    let pair: serde_json::Value = serde_json::from_str(include_str!("../testdata/bn256Pairing.json")).unwrap();
    for v in pair.as_array().unwrap() {
        run_pre(8, v["Input"].as_str().unwrap(), v["Expected"].as_str().unwrap());
    }
    let me: serde_json::Value = serde_json::from_str(include_str!("../testdata/modexp.json")).unwrap();
    for v in me.as_array().unwrap() {
        run_pre(5, v["Input"].as_str().unwrap(), v["Expected"].as_str().unwrap());
    }
    let bl: serde_json::Value = serde_json::from_str(include_str!("../testdata/blake2F.json")).unwrap();
    for v in bl.as_array().unwrap() {
        run_pre(9, v["Input"].as_str().unwrap(), v["Expected"].as_str().unwrap());
    }

    let mut out = [0u8; 32];
    assert_eq!(precompiles::run(2, b"", &mut out), PreResult::Ok(32));
    assert_eq!(
        enc(&out),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(precompiles::run(4, b"xyz", &mut out), PreResult::Ok(3));
    assert_eq!(&out[..3], b"xyz");
}

#[test]
fn privkey_one_address() {
    use k256::ecdsa::SigningKey;
    use k256::elliptic_curve::sec1::ToEncodedPoint;
    let mut sk_bytes = [0u8; 32];
    sk_bytes[31] = 1;
    let sk = SigningKey::from_bytes((&sk_bytes).into()).unwrap();
    let pt = sk.verifying_key().to_encoded_point(false);
    let dig = keccak(&pt.as_bytes()[1..]);
    assert_eq!(
        enc(&dig[12..]),
        "7e5f4552091a69125d5dfcb7b8c2659029395bdf"
    );
}

#[test]
fn keccakf1600_vectors() {
    // EIP-8563 vector 1: all-zero state.
    let mut state = [0u8; 200];
    evm_rt::keccak::permute(&mut state);
    let got = enc(&state);
    assert_eq!(
        got,
        "e7dde140798f25f18a47c033f9ccd584eea95aa61e2698d54d49806f304715bd\
         57d05362054e288bd46f8e7f2da497ffc44746a4a0e5fe90762e19d60cda5b8c\
         9c05191bf7a630ad64fc8fd0b75a933035d617233fa95aeb0321710d26e6a6a9\
         5f55cfdb167ca58126c84703cd31b8439f56a5111a2ff20161aed9215a63e505\
         f270c98cf2febe641166c47b95703661cb0ed04f555a7cb8c832cf1c8ae83e8c\
         14263aae22790c94e409c5a224f94118c26504e72635f5163ba1307fe944f675\
         49a2ec5c7bfff1ea"
            .replace([' ', '\n'], "")
            .as_str()
    );
    // EIP-8563 vector 2: empty SHA3-256 block (0x06 at 0, 0x80 at 135).
    let mut st = [0u8; 200];
    st[0] = 0x06;
    st[135] = 0x80;
    evm_rt::keccak::permute(&mut st);
    assert_eq!(
        enc(&st[..32]),
        "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"
    );
}
