import EvmSpec.MachineF1600Vectors

/-! Executable EIP-8563 model and vectors. The permutation, fork gate, gas and
memory expansion, stack effect, PC update, and complete writeback are checked
here. Memory-aware agreement with the extracted reference frame is proved in
`F1600Agreement`; the instruction-level Thumb handler projection remains a
separate obligation. -/
