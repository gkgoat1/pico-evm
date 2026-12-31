import EvmSpec.MachineF1600Vectors

/-! Executable EIP-8563 model and vectors. The permutation, fork gate, gas and
memory expansion, stack effect, PC update, and complete writeback are checked
here. Agreement with the Thumb handler and the memory-aware reference frame is
a separate obligation. -/
