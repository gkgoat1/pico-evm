-- [mpc_ref]: external functions.
-- Seeded by hax from Extraction/FunsExternal_Template.lean: fill the holes.
-- hax never modifies this file; after re-extraction, compare it against the
-- regenerated template to see what changed.
module
public import Aeneas
public import CoreModels
public import MpcRef.Extraction.Types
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
open mpc_ref

/-- [mpc_ref::floram::{impl core::fmt::Debug for mpc_ref::floram::Correction}::fmt]:
    Source: 'crates/mpc-ref/src/floram.rs', lines 20:22-20:27
    Visibility: public -/
axiom floram.Correction.Insts.CoreFmtDebug.fmt
  :
  floram.Correction → core.fmt.Formatter → RustM ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter × (core.fmt.Formatter →
    core.fmt.Formatter))

/-- [mpc_ref::floram::{impl core::fmt::Debug for mpc_ref::floram::DpfKey}::fmt]:
    Source: 'crates/mpc-ref/src/floram.rs', lines 30:22-30:27
    Visibility: public -/
axiom floram.DpfKey.Insts.CoreFmtDebug.fmt
  :
  floram.DpfKey → core.fmt.Formatter → RustM ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter × (core.fmt.Formatter →
    core.fmt.Formatter))

/-- [mpc_ref::floram::{impl core::fmt::Debug for mpc_ref::floram::Expand}::fmt]:
    Source: 'crates/mpc-ref/src/floram.rs', lines 40:22-40:27
    Visibility: public -/
axiom floram.Expand.Insts.CoreFmtDebug.fmt
  :
  floram.Expand → core.fmt.Formatter → RustM ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter × (core.fmt.Formatter →
    core.fmt.Formatter))

/-- [mpc_ref::floram::{impl core::fmt::Debug for mpc_ref::floram::WriteTouch}::fmt]:
    Source: 'crates/mpc-ref/src/floram.rs', lines 207:22-207:27
    Visibility: public -/
axiom floram.WriteTouch.Insts.CoreFmtDebug.fmt
  :
  floram.WriteTouch → core.fmt.Formatter → RustM ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter × (core.fmt.Formatter →
    core.fmt.Formatter))

/-- [mpc_ref::floram::{impl core::fmt::Debug for mpc_ref::floram::ReadOut}::fmt]:
    Source: 'crates/mpc-ref/src/floram.rs', lines 214:22-214:27
    Visibility: public -/
axiom floram.ReadOut.Insts.CoreFmtDebug.fmt
  :
  floram.ReadOut → core.fmt.Formatter → RustM ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter × (core.fmt.Formatter →
    core.fmt.Formatter))

/-- [mpc_ref::floram::{impl core::fmt::Debug for mpc_ref::floram::StashSlot}::fmt]:
    Source: 'crates/mpc-ref/src/floram.rs', lines 224:22-224:27
    Visibility: public -/
axiom floram.StashSlot.Insts.CoreFmtDebug.fmt
  :
  floram.StashSlot → core.fmt.Formatter → RustM ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter × (core.fmt.Formatter →
    core.fmt.Formatter))

/-- [mpc_ref::floram::{impl core::fmt::Debug for mpc_ref::floram::PartyRam}::fmt]:
    Source: 'crates/mpc-ref/src/floram.rs', lines 241:22-241:27
    Visibility: public -/
axiom floram.PartyRam.Insts.CoreFmtDebug.fmt
  :
  floram.PartyRam → core.fmt.Formatter → RustM ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter × (core.fmt.Formatter →
    core.fmt.Formatter))

/-- [mpc_ref::floram::{impl core::fmt::Debug for mpc_ref::floram::Floram}::fmt]:
    Source: 'crates/mpc-ref/src/floram.rs', lines 263:22-263:27
    Visibility: public -/
axiom floram.Floram.Insts.CoreFmtDebug.fmt
  :
  floram.Floram → core.fmt.Formatter → RustM ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter × (core.fmt.Formatter →
    core.fmt.Formatter))

/-- [mpc_ref::floram::{impl core::fmt::Debug for mpc_ref::floram::FloramError}::fmt]:
    Source: 'crates/mpc-ref/src/floram.rs', lines 420:22-420:27
    Visibility: public -/
axiom floram.FloramError.Insts.CoreFmtDebug.fmt
  :
  floram.FloramError → core.fmt.Formatter → RustM ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter × (core.fmt.Formatter →
    core.fmt.Formatter))

/-- [mpc_ref::{impl core::fmt::Debug for mpc_ref::Share}::fmt]:
    Source: 'crates/mpc-ref/src/lib.rs', lines 35:22-35:27
    Visibility: public -/
axiom Share.Insts.CoreFmtDebug.fmt
  :
  Share → core.fmt.Formatter → RustM ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter × (core.fmt.Formatter →
    core.fmt.Formatter))

/-- [mpc_ref::{impl core::fmt::Debug for mpc_ref::Triple}::fmt]:
    Source: 'crates/mpc-ref/src/lib.rs', lines 41:22-41:27
    Visibility: public -/
axiom Triple.Insts.CoreFmtDebug.fmt
  :
  Triple → core.fmt.Formatter → RustM ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter × (core.fmt.Formatter →
    core.fmt.Formatter))

/-- [mpc_ref::{impl core::fmt::Debug for mpc_ref::Mul}::fmt]:
    Source: 'crates/mpc-ref/src/lib.rs', lines 48:22-48:27
    Visibility: public -/
axiom Mul.Insts.CoreFmtDebug.fmt
  :
  Mul → core.fmt.Formatter → RustM ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter × (core.fmt.Formatter →
    core.fmt.Formatter))

/-- [mpc_ref::{impl core::fmt::Debug for mpc_ref::Scan}::fmt]:
    Source: 'crates/mpc-ref/src/lib.rs', lines 170:16-170:21
    Visibility: public -/
axiom Scan.Insts.CoreFmtDebug.fmt
  :
  Scan → core.fmt.Formatter → RustM ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter × (core.fmt.Formatter →
    core.fmt.Formatter))

/-- [mpc_ref::{impl core::fmt::Debug for mpc_ref::Guest}::fmt]:
    Source: 'crates/mpc-ref/src/lib.rs', lines 189:22-189:27
    Visibility: public -/
axiom Guest.Insts.CoreFmtDebug.fmt
  :
  Guest → core.fmt.Formatter → RustM ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter × (core.fmt.Formatter →
    core.fmt.Formatter))

/-- [mpc_ref::rv32::{impl core::fmt::Debug for mpc_ref::rv32::StepError}::fmt]:
    Source: 'crates/mpc-ref/src/rv32.rs', lines 19:22-19:27
    Visibility: public -/
axiom rv32.StepError.Insts.CoreFmtDebug.fmt
  :
  rv32.StepError → core.fmt.Formatter → RustM ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter × (core.fmt.Formatter →
    core.fmt.Formatter))

/-- [mpc_ref::rv32::{impl core::fmt::Debug for mpc_ref::rv32::RvGuest}::fmt]:
    Source: 'crates/mpc-ref/src/rv32.rs', lines 34:16-34:21
    Visibility: public -/
axiom rv32.RvGuest.Insts.CoreFmtDebug.fmt
  :
  rv32.RvGuest → core.fmt.Formatter → RustM ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter × (core.fmt.Formatter →
    core.fmt.Formatter))

