//! Line-oriented cases shared by the in-image runner and the host driver.
//!
//! A spec names the code it loads and the calls it makes. It does not name
//! another spec. `load` is a fixture file or a built-in program. `call` is one
//! transaction. `ok`, `word`, and `bad` check the previous call.

pub const MAX_LOADS: usize = 4;
pub const MAX_STEPS: usize = 12;
pub const MAX_WORDS: usize = 4;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Load<'a> {
    /// Fixture tag and the file name the host driver opens.
    File { tag: u8, name: &'a str },
    /// Program built by both runners (`far`, `high`).
    Prog { tag: u8, name: &'a str },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step<'a> {
    Call { tag: u8, sig: &'a str, words: [u64; MAX_WORDS], nwords: u8 },
    Ok,
    Word(u64),
    Bad,
}

#[derive(Clone, Copy, Debug)]
pub struct Spec<'a> {
    pub name: &'a str,
    pub loads: [Option<Load<'a>>; MAX_LOADS],
    pub nloads: u8,
    pub steps: [Option<Step<'a>>; MAX_STEPS],
    pub nsteps: u8,
}

impl<'a> Spec<'a> {
    pub fn loads(&self) -> impl Iterator<Item = Load<'a>> + '_ {
        self.loads.iter().take(self.nloads as usize).filter_map(|l| *l)
    }

    pub fn steps(&self) -> impl Iterator<Item = Step<'a>> + '_ {
        self.steps.iter().take(self.nsteps as usize).filter_map(|s| *s)
    }
}

pub fn parse(text: &str) -> Result<Spec<'_>, ()> {
    let mut spec = Spec {
        name: "",
        loads: [None; MAX_LOADS],
        nloads: 0,
        steps: [None; MAX_STEPS],
        nsteps: 0,
    };
    for raw in text.lines() {
        let line = raw.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        let mut parts = line.split_whitespace();
        let head = parts.next().ok_or(())?;
        match head {
            "name" => {
                spec.name = parts.next().ok_or(())?;
                if parts.next().is_some() {
                    return Err(());
                }
            }
            "load" => {
                let kind = parts.next().ok_or(())?;
                let tag: u8 = parts.next().ok_or(())?.parse().map_err(|_| ())?;
                let name = parts.next().ok_or(())?;
                if parts.next().is_some() || spec.nloads as usize >= MAX_LOADS {
                    return Err(());
                }
                let load = match kind {
                    "file" => Load::File { tag, name },
                    "prog" => Load::Prog { tag, name },
                    _ => return Err(()),
                };
                spec.loads[spec.nloads as usize] = Some(load);
                spec.nloads += 1;
            }
            "call" => {
                let tag: u8 = parts.next().ok_or(())?.parse().map_err(|_| ())?;
                let sig = parts.next().ok_or(())?;
                let mut words = [0u64; MAX_WORDS];
                let mut nwords = 0u8;
                for part in parts {
                    if nwords as usize >= MAX_WORDS {
                        return Err(());
                    }
                    words[nwords as usize] = parse_u64(part)?;
                    nwords += 1;
                }
                push_step(
                    &mut spec,
                    Step::Call { tag, sig, words, nwords },
                )?;
            }
            "ok" => push_step(&mut spec, Step::Ok)?,
            "word" => {
                let n = parse_u64(parts.next().ok_or(())?)?;
                if parts.next().is_some() {
                    return Err(());
                }
                push_step(&mut spec, Step::Word(n))?;
            }
            "bad" => push_step(&mut spec, Step::Bad)?,
            _ => return Err(()),
        }
    }
    if spec.name.is_empty() || spec.nsteps == 0 {
        return Err(());
    }
    Ok(spec)
}

fn push_step<'a>(spec: &mut Spec<'a>, step: Step<'a>) -> Result<(), ()> {
    if spec.nsteps as usize >= MAX_STEPS {
        return Err(());
    }
    spec.steps[spec.nsteps as usize] = Some(step);
    spec.nsteps += 1;
    Ok(())
}

fn parse_u64(text: &str) -> Result<u64, ()> {
    if let Some(hex) = text.strip_prefix("0x") {
        u64::from_str_radix(hex, 16).map_err(|_| ())
    } else {
        text.parse().map_err(|_| ())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn counter_spec_names_only_its_code() {
        let text = "\
name counter
load file 1 Counter.bin
call 1 inc()
ok
call 1 n()
word 1
";
        let spec = parse(text).unwrap();
        assert_eq!(spec.name, "counter");
        assert_eq!(spec.nloads, 1);
        assert_eq!(spec.loads().next(), Some(Load::File { tag: 1, name: "Counter.bin" }));
        let mut steps = spec.steps();
        assert!(matches!(steps.next(), Some(Step::Call { sig: "inc()", .. })));
        assert_eq!(steps.next(), Some(Step::Ok));
        assert!(matches!(steps.next(), Some(Step::Call { sig: "n()", .. })));
        assert_eq!(steps.next(), Some(Step::Word(1)));
    }
}
