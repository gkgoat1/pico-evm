import EvmSpec.MachineF1600Vectors

/-! Executable EIP-8563 model and vectors. The permutation, fork gate, gas and
memory expansion, stack effect, PC update, and complete writeback are checked
here. Memory-aware agreement with the extracted reference frame is proved in
`F1600Agreement`; the core Thumb handler projection is proved in `ThumbF1600`.
Handler-entry/dispatch and host-table ABI instantiation remain separate. -/
