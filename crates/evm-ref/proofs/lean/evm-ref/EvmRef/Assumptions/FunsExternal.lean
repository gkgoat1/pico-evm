-- [evm_ref]: external functions.
-- Seeded by hax from Extraction/FunsExternal_Template.lean: fill the holes.
-- hax never modifies this file; after re-extraction, compare it against the
-- regenerated template to see what changed.
module
public import Aeneas
public import CoreModels
public import EvmRef.Extraction.Types
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow Error
open Std.Do
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048
open evm_ref

/-- [evm_ref::{impl core::fmt::Debug for evm_ref::Status}::fmt]:
    Source: 'crates/evm-ref/src/lib.rs', lines 19:22-19:27
    Visibility: public -/
axiom Status.Insts.CoreFmtDebug.fmt
  :
  Status → core.fmt.Formatter → RustM ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter × (core.fmt.Formatter →
    core.fmt.Formatter))

/-- [evm_ref::{impl core::fmt::Debug for evm_ref::Machine}::fmt]:
    Source: 'crates/evm-ref/src/lib.rs', lines 28:16-28:21
    Visibility: public -/
axiom Machine.Insts.CoreFmtDebug.fmt
  :
  Machine → core.fmt.Formatter → RustM ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter × (core.fmt.Formatter →
    core.fmt.Formatter))

