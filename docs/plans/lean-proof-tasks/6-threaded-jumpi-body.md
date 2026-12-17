# Connect threaded JUMPI to the jump helper

## 1. Where this task sits

Phase 6 Handler equivalence. Identify when the ordered handler invokes the threaded jump helper.

## 2. What the developer needs to know

- ThumbJumpStack.lean — which branch consumes the destination?
- Use the ordered pop result as the cutpoint.
- Run `scripts/check-lean-proofs.sh`.

## 3. The workflow

1. Read the source above and identify the cutpoint.
2. Expose taken and not-taken paths without duplicating the ordered body.
3. Audit the resulting theorem and commit.

## 4. The test cases

A zero condition retains the next stream PC; a nonzero condition calls the helper.
