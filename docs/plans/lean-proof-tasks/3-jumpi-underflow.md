# Check JUMPI on a short stack

## 1. Where this task sits

Phase 3 EVM model — complete the JUMPI stack cases after target-word agreement.
This task compares underflow outcomes, not Thumb stack checks or gas exhaustion.

## 2. What the developer needs to know

- `crates/evm-ref/src/lib.rs` — which operand gets popped first?
- `EvmRef/Verification/StopRefinement.lean` — how does the ADD proof handle a singleton stack?
- `EvmRef/Verification/Guillotine.lean` — how does the model report underflow without returning a state?
- Run `scripts/check-lean-proofs.sh` to check the theorem and its axiom footprint.

## 3. The workflow

1. Read the three files and restate the underflow claim.
2. Check the first and second pop failures in the extracted step.
3. Match both failures to the model's `stackUnderflow` error.
4. Run the proof check and commit.

## 4. The test cases

| Stack before JUMPI | Expected at the step boundary |
| --- | --- |
| Empty | Both report underflow. Rust leaves the stack empty and PC unchanged. |
| Destination only | Both report underflow. Rust consumes the destination and leaves PC unchanged. |
