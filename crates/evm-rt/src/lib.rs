//! Host half of an RP2040 EVM.
//!
//! The interpreter itself is Thumb assembly (`evm_exec`). This crate is the
//! environment it calls: Keccak, Merkle code loading, sealed storage, the
//! Ethereum precompiles, and the call rules for `msg.sender`.

#![no_std]

pub mod abi;
pub mod bc;
pub mod fixtures;
pub mod keccak;
pub mod limits;
pub mod machine;
pub mod merkle;
pub mod page;
pub mod precompiles;
pub mod spec;
pub mod storage;
pub mod thread;
pub mod word;
