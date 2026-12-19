# Task: end-to-end handler success for ADD and MUL

## The gap

Two proofs existed per handler and nothing connected them:

| Body | Exit |
| --- | --- |
| `ThumbAddSuccess.ordered_success` | `ThumbAddExit.fromFrame_resume` |
| `ThumbMulStack.ordered_success` | `ThumbMulExit.fromFrame_resume` |

A caller holding a running machine had to wire body-to-exit by hand, repeatedly,
for each handler. That is where a mistake would go unnoticed: the body proof
says the stack agrees, the exit proof says the tail resumes, but nothing says the
exit runs on *that* body's memory.

## Delivered

`ThumbAddHandler.success_to_continuation` and
`ThumbMulHandler.success_to_continuation`, both axiom-gated.

Each takes a running machine, the documented frame layout, and the ABI-supplied
product buffer (MUL only), and concludes:

```text
evm_ref.step m = ok (.Running, m')
m'.pc.val = m.pc.val + 1
r.status = 0
r.height.toNat = m'.stack.val.length
ThumbPush.StackMatch r.mem base.toNat m'.stack.val
fromFrame … = some (r, { pc := target &&& ~1, r0 := target, r1 := savedLR, … }, sp + 8)
```

So one theorem now spans the body, the extracted-step agreement, and the resume.
The exit premises are stated as functions of the body's outcome
(`∀ r, r.status = 0 → wordView r.mem …`), because the body's final memory is what
the tail reads — not the entry memory.

## MUL specifics

`ThumbMulStack.ordered_success` takes `prod` as a free `Nat`, while
`ThumbMulExit.fromFrame_resume` requires the concrete `(productSp handlerSp).toNat`.
The composition carries `hprodEq : prod = (productSp handlerSp).toNat` and rewrites
the body result before applying the exit. That equality is the ABI layout fact
`ThumbMulAbi.layout` establishes; it is not re-proved here.

## What I did not do

The underflow side is **not** composed, and deliberately so: `ThumbAddExit.haltFromFrame_short`
is already end-to-end — it concludes both the `evm_ref.step` result
(`.Underflow`, unchanged PC, empty stack) and the projected halt return in one
statement. Wrapping it would add a pass-through theorem with no new content.

I first wrote an `underflow_returns` stub ending in `True`. I removed it before
committing: a theorem concluding `True` from real-looking premises proves nothing
and would have been a vacuous checkpoint entry — the same failure mode I flagged
earlier in `pushWord_copies_at`.

## Not proven

- That the frame layout premises hold in the real firmware image.
- The wrapper's `push {r0, lr}` / status routing (`ThumbBinop`) — not re-proved.
- The helper ABI (`ThumbPushWord`) — not re-proved.
- Register effects of `blx`/`bx`.

## Verification

```text
EvmRef: 1870 jobs
MpcRef: 1858 jobs
```

Axioms: `propext`, `Classical.choice`, `Quot.sound`.