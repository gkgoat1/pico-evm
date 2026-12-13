module

public import Init

public section

/-! Firmware caps used by the planned EVM adapter. No external EVM model
is imported here. Host effects are not specified by this module. -/

namespace picoevm

def MAX_DEPTH : Nat := 4
def STACK_WORDS : Nat := 128
def MEM_LIMIT : Nat := 65536
def MAX_CODE : Nat := 24576
def RET_BYTES : Nat := 2048
def MEM_RESIDENT : Nat := 8192

def ConfigOK (stackLen memLen codeLen : Nat) : Prop :=
  stackLen ≤ STACK_WORDS ∧ memLen ≤ MEM_LIMIT ∧ codeLen ≤ MAX_CODE

/-- Firmware ABI return values, not discriminants of `evm_ref.Status`. -/
@[expose] def ST_OK : Nat := 0
def ST_REVERT : Nat := 1
def ST_INVALID : Nat := 2
def ST_UNDERFLOW : Nat := 3
def ST_PENDING : Nat := 9

end picoevm
