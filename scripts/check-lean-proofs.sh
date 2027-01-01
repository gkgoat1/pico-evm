#!/bin/sh
# Build both proof packages and reject nonstandard axioms in the checked claims.
set -eu
cd "$(dirname "$0")/.."
root=$(pwd)
sh scripts/check-thumb-stop.sh

check() (
    package=$1
    shift
    cd "crates/$package/proofs/lean/$package"
    if [ "$package" = evm-ref ]; then
        # Fetch pinned dependencies on a clean checkout before patching them.
        # The apply step fails clearly if that fetch did not produce EvmSpec.
        if [ ! -d .lake/packages/evm-lean-spec ]; then
            lake build || true
        fi
        sh "$root/scripts/apply-evm-ref-patches.sh"
    fi
    lake build
    {
        printf 'import %s\nimport Lean\n' "$1"
        shift
        for theorem do
            printf 'run_cmd do\n  let axioms ← Lean.collectAxioms ``%s\n' "$theorem"
            printf '%s\n' '  for axiomName in axioms do' \
                '    unless [``propext, ``Quot.sound, ``Classical.choice].contains axiomName do' \
                '      throwError "Unexpected axiom: {axiomName}"'
        done
    } | lake env lean --stdin
)

check evm-ref EvmRef EvmSpec.Keccak.zero_permutation \
    EvmSpec.Keccak.sha3_permutation_prefix EvmSpec.f1600_before_fork \
    EvmSpec.f1600_out_of_gas EvmSpec.f1600_success EvmSpec.f1600_writeback \
    PicoEvm.F1600Reference.write_loop PicoEvm.F1600Reference.f1600_prepare_eq \
    PicoEvm.F1600Reference.step_f1600_success PicoEvm.F1600Agreement.f1600_agreement \
    PicoEvm.F1600Agreement.f1600_underflow_agreement \
    PicoEvm.F1600Agreement.f1600_out_of_gas_agreement \
    PicoEvm.ThumbF1600.popWordStore_success \
    PicoEvm.ThumbF1600.mexpand_resident_agrees PicoEvm.ThumbF1600.hostWrite_agrees \
    PicoEvm.ThumbF1600.bodyAfterPop_agrees PicoEvm.ThumbF1600.body_agrees \
    PicoEvm.ThumbF1600.handler_success PicoEvm.ThumbF1600.handler_error \
    PicoEvm.ThumbF1600.handler_underflow \
    PicoEvm.ThumbF1600.bodyAfterPop_fit_error \
    PicoEvm.ThumbF1600.bodyAfterPop_expand_error \
    PicoEvm.ThumbF1600.bodyAfterPop_inLow_error \
    PicoEvm.ThumbF1600.bodyAfterPop_host_error \
    PicoEvm.ThumbF1600HandlerAgreement.f1600_handler_agreement \
    PicoEvm.ThumbPopHandler.pop_success_to_continuation \
    PicoEvm.ThumbNotHandler.not_success_to_continuation \
    PicoEvm.ThumbNotHandler.not_underflow_to_halt \
    PicoEvm.ThumbIszeroHandler.iszero_success_to_continuation \
    PicoEvm.ThumbIszeroHandler.iszero_underflow_to_halt \
    PicoEvm.ThumbLogicUnderflow.and_underflow_to_halt \
    PicoEvm.ThumbLogicUnderflow.or_underflow_to_halt \
    PicoEvm.ThumbLogicUnderflow.xor_underflow_to_halt \
    PicoEvm.ThumbLogicHandler.and_success_to_continuation \
    PicoEvm.ThumbLogicHandler.or_success_to_continuation \
    PicoEvm.ThumbLogicHandler.xor_success_to_continuation \
    PicoEvm.ThumbPopHandler.pop_underflow_to_halt \
    PicoEvm.StopRefinement.stop_agrees_with_reference_loop \
    PicoEvm.Guillotine.stop_agreement PicoEvm.Guillotine.invalid_agreement \
    PicoEvm.StopRefinement.invalid_agrees PicoEvm.StopRefinement.stop_returns \
    PicoEvm.Guillotine.jumpdest_agreement PicoEvm.Guillotine.stop_prefix_runs \
    PicoEvm.ThumbStop.jumpdestHandler_correct PicoEvm.ThumbDispatch.dispatchTail_correct \
    PicoEvm.StopRefinement.dispatch_stop_returns PicoEvm.Guillotine.push1_agreement \
    PicoEvm.ThumbAdd.extracted_digit_agrees PicoEvm.ThumbAdd.addDigits_word \
    PicoEvm.AddReference.wrapping_add_agrees PicoEvm.AddReference.wrapping_add_word \
    PicoEvm.ThumbAddMemory.run_outside PicoEvm.ThumbAddMemory.run_correct PicoEvm.ThumbAddMemory.run_agrees \
    PicoEvm.StopRefinement.reference_add_exact PicoEvm.ThumbAddMemory.stackBody_agrees \
    PicoEvm.ThumbAddMemory.stackBody_short PicoEvm.ThumbAddMemory.stackBody_underflow \
    PicoEvm.ThumbAddMemory.stackBodyStore_eq PicoEvm.ThumbAddMemory.pushFromFrame_eq \
    PicoEvm.ThumbAddMemory.stackBodyFromFrame_pop_error PicoEvm.ThumbAddMemory.stackBodyFromFrame_eq \
    PicoEvm.ThumbAddMemory.stackBodyFromFrame_short \
    PicoEvm.ThumbAddExit.tail_eq_done PicoEvm.ThumbAddExit.tail_missing PicoEvm.ThumbAddExit.tail_untagged_error \
    PicoEvm.ThumbAddExit.fromFrame_resume PicoEvm.ThumbAddExit.haltFromFrame_returns \
    PicoEvm.ThumbAddExit.haltFromFrame_short \
    PicoEvm.ThumbAddSuccess.ordered_success \
    PicoEvm.ThumbMul.byteProduct_exact PicoEvm.ThumbMul.byteProduct_bound PicoEvm.ThumbMul.rippleDigit_exact \
    PicoEvm.ThumbMul.rippleAt_length PicoEvm.ThumbMul.rippleAt_value \
    PicoEvm.ThumbMulMemory.rippleMem_outside PicoEvm.ThumbMulMemory.rippleMem_at PicoEvm.ThumbMulMemory.rippleMem_end \
    PicoEvm.ThumbMulMemory.rowMem_outside PicoEvm.ThumbMulMemory.rowMem_reads \
    PicoEvm.ThumbMulMemory.fullMem_reads PicoEvm.ThumbMulMemory.fullMem_outside \
    PicoEvm.ThumbMulMemory.lowMem_reads PicoEvm.ThumbMulMemory.lowMem_correct PicoEvm.ThumbMulMemory.lowMem_outside \
    PicoEvm.ThumbMulMemory.lowMem_reference PicoEvm.ThumbMulMemory.lowMem_reference_bytes \
    PicoEvm.ThumbMulStack.stackBody_short PicoEvm.ThumbMulStack.stackBody_underflow \
    PicoEvm.ThumbMulMemory.lowMem_storeWord \
    PicoEvm.ThumbMulStack.stackBody_agrees PicoEvm.ThumbMulStack.frameResult_eq_stackBody \
    PicoEvm.ThumbMulStack.frameBodyFromFrame_pop_error PicoEvm.ThumbMulStack.frameBodyFromFrame_eq \
    PicoEvm.ThumbMulStack.ordered_success PicoEvm.ThumbMulStack.ordered_underflow \
    PicoEvm.ThumbMulAbi.layout PicoEvm.ThumbMulAbi.aligned_calls PicoEvm.ThumbMulAbi.product_disjoint \
    PicoEvm.ThumbMulAbi.wrapper_saves_survive PicoEvm.ThumbMulAbi.wrapper_returns \
    PicoEvm.ThumbMulAbi.wrapper_save_bounds PicoEvm.ThumbMulAbi.frames_disjoint \
    PicoEvm.ThumbMulAbi.call_words_survive \
    PicoEvm.ThumbPushWord.pushWordView_eq_pushFromFrame \
    PicoEvm.ThumbPushWord.pushWord_reads PicoEvm.ThumbPushWord.pushWord_full \
    PicoEvm.ThumbPushWord.pushWord_success PicoEvm.ThumbPushWord.pushWord_copies_at \
    PicoEvm.ThumbPushWord.pushWord_height \
    PicoEvm.ThumbBinop.entrySave_fn PicoEvm.ThumbBinop.entrySave_lr \
    PicoEvm.ThumbBinop.popPair_saved PicoEvm.ThumbBinop.operandAddresses_eq \
    PicoEvm.ThumbBinop.route_error PicoEvm.ThumbBinop.route_error_halt \
    PicoEvm.ThumbBinop.route_success PicoEvm.ThumbBinop.route_success_untagged \
    PicoEvm.ThumbBinop.finish_success PicoEvm.ThumbBinop.finish_error \
    PicoEvm.ThumbBinop.wrapper_order \
    PicoEvm.ThumbBinopTail.tail_success_value PicoEvm.ThumbBinopTail.tail_error_value \
    PicoEvm.ThumbBinopTail.tail_route_isSome PicoEvm.ThumbBinopTail.tail_route_continue \
    PicoEvm.ThumbBinopTail.tail_route_halt \
    PicoEvm.ThumbAddHandler.success_to_continuation \
    PicoEvm.ThumbSub.digit_parts PicoEvm.ThumbSub.digit_correct \
    PicoEvm.ThumbSub.digit_borrow_le PicoEvm.ThumbSub.subDigits_correct \
    PicoEvm.ThumbSub.u8_hcast_i16_val PicoEvm.ThumbSub.i16_to_u8_val \
    PicoEvm.ThumbSub.i16_sub_val PicoEvm.ThumbSub.hcast_pair_inbounds \
    PicoEvm.ThumbSub.digit_at \
    PicoEvm.ThumbSub.preMask_eq_int PicoEvm.ThumbSub.noBorrow_eq_int \
    PicoEvm.ThumbSub.i16_add_val PicoEvm.ThumbSub.u8_narrow_eq \
    PicoEvm.ThumbSub.limb_borrow PicoEvm.ThumbSub.limb_noBorrow \
    PicoEvm.ThumbSub.chain_eq \
    PicoEvm.ThumbSub.body_borrow PicoEvm.ThumbSub.body_noBorrow \
    PicoEvm.ThumbSub.body_digit \
    PicoEvm.ThumbSub.subDigits_word PicoEvm.ThumbSub.subloop \
    PicoEvm.ThumbSub.wrapping_sub_agrees PicoEvm.ThumbSub.wrapping_sub_word \
    PicoEvm.XorReference.next32 PicoEvm.XorReference.next_lt PicoEvm.XorReference.next_val \
    PicoEvm.XorReference.body PicoEvm.XorReference.xor_loop \
    PicoEvm.XorReference.xor_word_agrees PicoEvm.XorReference.xor_word_word \
    PicoEvm.ThumbMulHandler.success_to_continuation \
    PicoEvm.ThumbMemory.load_storeWord_outside PicoEvm.ThumbMemory.load_store_same \
    PicoEvm.ThumbMulExit.fromFrame_resume PicoEvm.ThumbMulExit.haltFromFrame_returns \
    PicoEvm.ThumbMul.productRow_length PicoEvm.ThumbMul.productRow_value \
    PicoEvm.ThumbMul.productRows_value PicoEvm.ThumbMul.product_length PicoEvm.ThumbMul.product_exact \
    PicoEvm.ThumbMul.value_take PicoEvm.ThumbMul.lowProductBE_length PicoEvm.ThumbMul.lowProductBE_correct \
    PicoEvm.MulReference.digit_correct PicoEvm.MulReference.inner_body \
    PicoEvm.MulReference.repeat_byte PicoEvm.MulReference.carry_arithmetic PicoEvm.MulReference.carry_body_zero \
    PicoEvm.MulReference.carry_body PicoEvm.MulReference.carry_loop \
    PicoEvm.MulReference.inner_loop_total PicoEvm.MulReference.inner_loop_value \
    PicoEvm.MulReference.outer_loop_value PicoEvm.MulReference.lowBytes_value \
    PicoEvm.MulReference.wrapping_mul_slice PicoEvm.MulReference.wrapping_mul_word \
    PicoEvm.MulReference.wrapping_mul_thumb \
    PicoEvm.Guillotine.add_agreement PicoEvm.Guillotine.add_underflow_agreement \
    PicoEvm.StopRefinement.reference_mul_exact PicoEvm.StopRefinement.reference_mul_underflow \
    PicoEvm.Guillotine.mul_agreement PicoEvm.Guillotine.mul_underflow_agreement PicoEvm.Guillotine.mul_out_of_gas \
    PicoEvm.StopRefinement.reference_sub_exact PicoEvm.StopRefinement.reference_sub_underflow \
    PicoEvm.Guillotine.sub_agreement PicoEvm.Guillotine.sub_underflow_agreement \
    PicoEvm.Guillotine.sub_out_of_gas PicoEvm.Guillotine.CheckedBlock.prepend_sub \
    PicoEvm.StopRefinement.reference_xor_exact PicoEvm.StopRefinement.reference_xor_underflow \
    PicoEvm.Guillotine.xor_agreement PicoEvm.Guillotine.xor_underflow_agreement \
    PicoEvm.Guillotine.xor_out_of_gas PicoEvm.Guillotine.CheckedBlock.prepend_xor \
    PicoEvm.StopRefinement.ones_value PicoEvm.StopRefinement.ones_decode \
    PicoEvm.StopRefinement.xor_allOnes PicoEvm.StopRefinement.reference_not_exact \
    PicoEvm.StopRefinement.reference_not_underflow \
    PicoEvm.Guillotine.not_agreement PicoEvm.Guillotine.not_underflow_agreement \
    PicoEvm.Guillotine.not_out_of_gas PicoEvm.Guillotine.CheckedBlock.prepend_not \
    PicoEvm.StopRefinement.decode_byte_value PicoEvm.StopRefinement.reference_byte_exact \
    PicoEvm.Guillotine.byte_agreement PicoEvm.Guillotine.byte_underflow_agreement \
    PicoEvm.Guillotine.byte_out_of_gas PicoEvm.Guillotine.CheckedBlock.prepend_byte \
    PicoEvm.StopRefinement.decode_inj PicoEvm.StopRefinement.decode_zero_iff \
    PicoEvm.StopRefinement.word_iszero_agrees PicoEvm.StopRefinement.words_equal_agrees \
    PicoEvm.StopRefinement.reference_eq_exact PicoEvm.StopRefinement.reference_iszero_exact \
    PicoEvm.StopRefinement.reference_eq_underflow \
    PicoEvm.StopRefinement.reference_iszero_underflow \
    PicoEvm.Guillotine.eq_agreement PicoEvm.Guillotine.iszero_agreement \
    PicoEvm.BitwiseReference.and_word_word PicoEvm.BitwiseReference.or_word_word \
    PicoEvm.SignExtendReference.signextend_word_agrees \
    PicoEvm.SignExtendModel.decode_signextSpec \
    PicoEvm.Guillotine.signextend_agreement \
    PicoEvm.Guillotine.signextend_underflow_agreement \
    PicoEvm.Guillotine.signextend_out_of_gas \
    PicoEvm.Guillotine.CheckedBlock.prepend_signextend \
    PicoEvm.StopRefinement.reference_pop_exact \
    PicoEvm.StopRefinement.reference_pop_underflow \
    PicoEvm.Guillotine.pop_agreement \
    PicoEvm.Guillotine.pop_underflow_agreement \
    PicoEvm.Guillotine.pop_out_of_gas \
    PicoEvm.Guillotine.CheckedBlock.prepend_pop \
    PicoEvm.StopRefinement.reference_push0 \
    PicoEvm.Guillotine.push0_agreement \
    PicoEvm.Guillotine.push0_before_shanghai \
    PicoEvm.Guillotine.push0_overflow_agreement \
    PicoEvm.Guillotine.CheckedBlock.prepend_push0 \
    PicoEvm.StopRefinement.reference_pc_exact \
    PicoEvm.Guillotine.pc_agreement \
    PicoEvm.Guillotine.CheckedBlock.prepend_pc \
    PicoEvm.StopRefinement.reference_codesize_exact \
    PicoEvm.Guillotine.codesize_agreement \
    PicoEvm.Guillotine.CheckedBlock.prepend_codesize \
    PicoEvm.PushImmediate.push_loop \
    PicoEvm.PushImmediate.push_immediate_body \
    PicoEvm.PushImmediate.reference_push_immediate \
    PicoEvm.Guillotine.PushModel.beVal_foldl \
    PicoEvm.Guillotine.PushModel.bytesToNat_readPadded \
    PicoEvm.Guillotine.PushModel.push_loopValue \
    PicoEvm.Guillotine.push_range_agreement \
    PicoEvm.Guillotine.push_range_out_of_gas \
    PicoEvm.Guillotine.CheckedBlock.prepend_push \
    PicoEvm.Guillotine.truncated_push_range_outcomes \
    PicoEvm.Guillotine.push_range_overflow_agreement \
    PicoEvm.StopRefinement.dup_underflow \
    PicoEvm.StopRefinement.dup_success \
    PicoEvm.StopRefinement.dup_body \
    PicoEvm.StopRefinement.reference_dup_underflow \
    PicoEvm.StopRefinement.reference_dup_exact \
    PicoEvm.StopRefinement.swap_underflow \
    PicoEvm.StopRefinement.swap_success \
    PicoEvm.StopRefinement.swap_body \
    PicoEvm.StopRefinement.reference_swap_underflow \
    PicoEvm.StopRefinement.reference_swap_exact \
    PicoEvm.Guillotine.dup_agreement \
    PicoEvm.Guillotine.swap_agreement \
    PicoEvm.Guillotine.dup_out_of_gas \
    PicoEvm.Guillotine.swap_out_of_gas \
    PicoEvm.Guillotine.CheckedBlock.prepend_dup \
    PicoEvm.Guillotine.CheckedBlock.prepend_swap \
    PicoEvm.ThumbStackOps.dup_agrees_short \
    PicoEvm.ThumbStackOps.dup_agrees_deep \
    PicoEvm.ThumbStackOps.swap_agrees_short \
    PicoEvm.ThumbStackOps.swap_agrees_deep \
    PicoEvm.ThumbStackOps.ByteMemory.dupMem_stack \
    PicoEvm.ThumbStackOps.ByteMemory.swapMem_stack \
    PicoEvm.ThumbStackOps.ByteMemory.dup_byte_agrees \
    PicoEvm.ThumbStackOps.ByteMemory.dup_byte_agrees_deep \
    PicoEvm.ThumbStackOps.ByteMemory.swap_byte_agrees_short \
    PicoEvm.ThumbStackOps.ByteMemory.swap_byte_agrees_deep \
    PicoEvm.StopRefinement.reference_signextend_exact \
    PicoEvm.StopRefinement.reference_signextend_underflow \
    PicoEvm.StopRefinement.words_slt_agrees \
    PicoEvm.StopRefinement.reference_slt_exact PicoEvm.StopRefinement.reference_sgt_exact \
    PicoEvm.StopRefinement.reference_slt_underflow PicoEvm.StopRefinement.reference_sgt_underflow \
    PicoEvm.Guillotine.slt_agreement PicoEvm.Guillotine.sgt_agreement \
    PicoEvm.Guillotine.slt_underflow_agreement PicoEvm.Guillotine.sgt_underflow_agreement \
    PicoEvm.Guillotine.slt_out_of_gas PicoEvm.Guillotine.sgt_out_of_gas \
    PicoEvm.Guillotine.CheckedBlock.prepend_slt PicoEvm.Guillotine.CheckedBlock.prepend_sgt \
    PicoEvm.StopRefinement.words_lt_agrees \
    PicoEvm.StopRefinement.reference_lt_exact PicoEvm.StopRefinement.reference_gt_exact \
    PicoEvm.StopRefinement.reference_lt_underflow PicoEvm.StopRefinement.reference_gt_underflow \
    PicoEvm.Guillotine.lt_agreement PicoEvm.Guillotine.gt_agreement \
    PicoEvm.Guillotine.lt_underflow_agreement PicoEvm.Guillotine.gt_underflow_agreement \
    PicoEvm.Guillotine.lt_out_of_gas PicoEvm.Guillotine.gt_out_of_gas \
    PicoEvm.Guillotine.CheckedBlock.prepend_lt PicoEvm.Guillotine.CheckedBlock.prepend_gt \
    PicoEvm.StopRefinement.reference_and_exact PicoEvm.StopRefinement.reference_or_exact \
    PicoEvm.StopRefinement.reference_and_underflow PicoEvm.StopRefinement.reference_or_underflow \
    PicoEvm.Guillotine.and_agreement PicoEvm.Guillotine.or_agreement \
    PicoEvm.Guillotine.and_underflow_agreement PicoEvm.Guillotine.or_underflow_agreement \
    PicoEvm.Guillotine.and_out_of_gas PicoEvm.Guillotine.or_out_of_gas \
    PicoEvm.Guillotine.CheckedBlock.prepend_and PicoEvm.Guillotine.CheckedBlock.prepend_or \
    PicoEvm.Guillotine.eq_underflow_agreement PicoEvm.Guillotine.iszero_underflow_agreement \
    PicoEvm.Guillotine.eq_out_of_gas PicoEvm.Guillotine.iszero_out_of_gas \
    PicoEvm.Guillotine.CheckedBlock.prepend_eq PicoEvm.Guillotine.CheckedBlock.prepend_iszero \
    PicoEvm.StopRefinement.reference_sload_pending PicoEvm.Guillotine.sload_pending_boundary \
    PicoEvm.Guillotine.push1_overflow_agreement \
    PicoEvm.ThumbDispatch.threadedTail_correct PicoEvm.ThumbDispatch.nonpagedNext_eq \
    PicoEvm.Guillotine.CheckedBlock.runs PicoEvm.Guillotine.CheckedBlock.prepend_push1 \
    PicoEvm.Guillotine.CheckedBlock.prepend_add PicoEvm.Guillotine.CheckedBlock.prepend_mul \
    PicoEvm.Guillotine.CheckedBlock.prepend_jumpdest \
    PicoEvm.Guillotine.CheckedBlock.prepend_jumpi \
    PicoEvm.StopRefinement.byte_jumpdest_agrees PicoEvm.StopRefinement.threaded_jumpdest_agrees \
    PicoEvm.Guillotine.eof_runs \
    PicoEvm.Guillotine.truncated_push1_outcomes PicoEvm.StopRefinement.byte_eof_returns \
    PicoEvm.JumpScan.agrees PicoEvm.JumpScan.lookup_agrees PicoEvm.JumpScan.validJumpdest_fetch \
    PicoEvm.StopRefinement.target_decode PicoEvm.Guillotine.target_decode_value \
    PicoEvm.StopRefinement.reference_jump PicoEvm.StopRefinement.reference_jump_valid \
    PicoEvm.StopRefinement.reference_jump_invalid_target PicoEvm.StopRefinement.reference_jump_oversized \
    PicoEvm.StopRefinement.reference_jump_underflow \
    PicoEvm.Guillotine.jump_agreement PicoEvm.Guillotine.jump_underflow_agreement \
    PicoEvm.Guillotine.jump_out_of_gas PicoEvm.Guillotine.CheckedBlock.prepend_jump \
    PicoEvm.Guillotine.jumpi_agreement PicoEvm.Guillotine.jumpi_underflow_agreement \
    PicoEvm.ThumbPush.push1_agrees PicoEvm.ThumbPush.truncated_agrees PicoEvm.ThumbPush.full_stack \
    PicoEvm.ThumbByteLoop.zero_at PicoEvm.ThumbByteLoop.copy_at \
    PicoEvm.ThumbMemory.wordView_congr PicoEvm.ThumbMemory.wordView_storeWord \
    PicoEvm.ThumbMemory.storeWords_outside PicoEvm.ThumbMemory.load_storeWords \
    PicoEvm.ThumbMemory.copy_storeWord PicoEvm.ThumbPop.pop2Store_eq PicoEvm.ThumbPop.pop2Store_height \
    PicoEvm.ThumbPush.push1Bytes_at PicoEvm.ThumbPush.push1Bytes_agrees \
    PicoEvm.ThumbPush.slotAddress_toNat PicoEvm.ThumbPush.push1_stack_agrees \
    PicoEvm.ThumbReturn.doneTail_success PicoEvm.ThumbReturn.doneTail_error \
    PicoEvm.ThumbReturn.doneTail_untagged_error PicoEvm.ThumbPush.truncated_returns \
    PicoEvm.ThumbReturn.prologue_addresses PicoEvm.ThumbReturn.prologue_halt_restores \
    PicoEvm.ThumbJump.condition_agrees PicoEvm.ThumbJump.fitU32_agrees PicoEvm.ThumbJump.fitU32_word \
    PicoEvm.ThumbJump.isDest_eq PicoEvm.ThumbJump.isDest_agrees PicoEvm.ThumbJump.isDest_success_iff \
    PicoEvm.ThumbJump.buildBitmap_match PicoEvm.ThumbJump.buildBitmap_outside \
    PicoEvm.ThumbJump.byteJumpiStack_withBitmap \
    PicoEvm.ThumbJump.byteJumpi_agrees \
    PicoEvm.ThumbPop.pop2_success PicoEvm.ThumbPop.pop2_empty PicoEvm.ThumbPop.pop2_singleton \
    PicoEvm.ThumbPop.pop2Store_operands \
    PicoEvm.ThumbJump.byteJumpiStack_agrees PicoEvm.ThumbJump.byteJumpiStack_underflow \
    PicoEvm.ThumbJump.byteJumpi_congr PicoEvm.ThumbJump.byteJumpiStackStore_eq \
    PicoEvm.ThumbJump.byteJumpiSaveTarget_eq PicoEvm.ThumbJump.byteJumpiStackWrites_eq \
    PicoEvm.ThumbReturn.doneTail_halt_returns \
    PicoEvm.ThumbJump.finishJumpi_resume PicoEvm.ThumbJump.finishJumpi_halt \
    PicoEvm.ThumbPop.pop2_outside PicoEvm.ThumbJump.pop2_word_preserved \
    PicoEvm.ThumbJump.byteJumpiExit_resume PicoEvm.ThumbJump.byteJumpiExit_halt \
    PicoEvm.ThumbJump.byteJumpiStackWrites_preserves_word \
    PicoEvm.ThumbJump.byteJumpiExitWrites_resume PicoEvm.ThumbJump.byteJumpiExitWrites_halt \
    PicoEvm.ThumbJump.loadJumpiFrame_correct PicoEvm.ThumbJump.loadJumpiFrame_missing_scratch \
    PicoEvm.ThumbJump.byteJumpiFromFrame_agrees PicoEvm.ThumbJump.byteJumpiFromFrame_underflow \
    PicoEvm.ThumbPop.popWordFromFrame_empty PicoEvm.ThumbPop.popWordFromFrame_eq \
    PicoEvm.ThumbPop.pop2FromFrame_short \
    PicoEvm.ThumbPop.pop2FromFrame_eq PicoEvm.ThumbPop.pop2Store_outside PicoEvm.ThumbPop.pop2Store_preserves_word \
    PicoEvm.ThumbJump.byteJumpiWithPopReloads_eq PicoEvm.ThumbJump.orderedPop_validationInputs \
    PicoEvm.ThumbJump.orderedPop_validates \
    PicoEvm.ThumbJump.isDestFromFrame_eq PicoEvm.ThumbJump.isDestFromFrame_oob \
    PicoEvm.ThumbJump.takeJumpFromFrame_eq PicoEvm.ThumbJump.takeJumpFromFrame_valid \
    PicoEvm.ThumbJump.BitmapMatch.storeWord PicoEvm.ThumbJump.takeJumpFromFrame_accepts \
    PicoEvm.ThumbJump.byteJumpiOrdered_eq \
    PicoEvm.ThumbJump.byteJumpiOrderedExit_eq PicoEvm.ThumbJump.byteJumpiOrderedExit_missing \
    PicoEvm.ThumbJump.routeJump_byte PicoEvm.ThumbJump.routeJump_threaded PicoEvm.ThumbJump.jumpMap_address \
    PicoEvm.ThumbJump.takeJumpWithMap_byte PicoEvm.ThumbJump.jumpiOrderedWithMap_byte \
    PicoEvm.ThumbJump.takeJumpWithMap_rejected PicoEvm.ThumbJump.takeJumpWithMap_threaded \
    PicoEvm.ThumbJump.jumpiOrderedWithMap_underflow PicoEvm.ThumbJump.jumpiOrderedWithMap_fallthrough \
    PicoEvm.ThumbJump.jumpiOrderedWithMap_taken PicoEvm.ThumbJump.jumpiOrderedWithMap_next \
    PicoEvm.ThumbJump.resumeThreadedJumpi_eq \
    PicoEvm.ThreadImage.walk_jumpdests PicoEvm.ThreadImage.walk_fetch PicoEvm.ThreadImage.image_addresses \
    PicoEvm.ThreadImage.mapWord_gap PicoEvm.ThreadImage.destination \
    PicoEvm.ThreadImage.install_outside PicoEvm.ThreadImage.install_matches PicoEvm.ThreadImage.matches_preserved \
    PicoEvm.ThreadImage.matches_after_validation \
    PicoEvm.ThreadImage.jumpi_next PicoEvm.ThreadImage.jumpi_next_of_bitmap \
    PicoEvm.ThreadImage.jumpi_nonpaged_of_bitmap PicoEvm.ThreadImage.jumpi_nonpaged_of_stack \
    PicoEvm.ThumbJump.reference_jumpi_taken PicoEvm.ThreadImage.jumpi_dispatch_agrees \
    PicoEvm.ThumbJump.reference_jumpdest_at_valid_target PicoEvm.ThumbJump.reference_jumpi_jumpdest \
    PicoEvm.ThreadImage.jumpi_jumpdest_agrees
check mpc-ref MpcRef MpcRef.Algebra.beaver_open MpcRef.IdealMasks.openings_coupled \
    MpcRef.RegisterLogic.clear_u32_correct MpcRef.RegisterLogic.xor_regs_local \
    MpcRef.Rv32Compare.signed_lt_correct MpcRef.IdealMasks.adaptive_openings_coupled \
    MpcRef.BitwiseCircuit.Expr.shared_correct MpcRef.ShareEncoding.from_u32_shares_correct \
    MpcRef.ShareEncoding.from_u32_shares_open MpcRef.ShareEncoding.xor_regs_open \
    MpcRef.ShareEncoding.xor_regs_encoded \
    MpcRef.ShareEncoding.xor_imm_open MpcRef.ShareEncoding.and_imm_open MpcRef.ShareEncoding.or_imm_open \
    MpcRef.Rv32Xor.decode_xor MpcRef.Rv32Xor.step_xor_total MpcRef.Rv32Xor.step_xor_encoded \
    MpcRef.Rv32Xor.simulate_xor_registers MpcRef.Rv32Xor.simulate_xor_lane \
    MpcRef.Rv32Xor.simulateXorLane_length MpcRef.Rv32Xor.run_supplied_xor_total \
    MpcRef.Rv32Xor.run_supplied_xor_views MpcRef.Rv32Xor.run_supplied_xor_same_view \
    MpcRef.Rv32Xor.run_body_eof MpcRef.Rv32Xor.run_body_fetch \
    MpcRef.Rv32Xor.LinearTrace.supplied MpcRef.Rv32Xor.LinearTrace.pc_eq MpcRef.Rv32Xor.LinearTrace.fetched \
    MpcRef.Rv32Xor.run_loop_xor_suffix MpcRef.Rv32Xor.run_xor_eq MpcRef.Rv32Xor.run_xor_views \
    MpcRef.Rv32Xor.clear_binary_writeback MpcRef.Rv32Xor.step_xor_clear MpcRef.Rv32Xor.run_supplied_xor_clear \
    MpcRef.Rv32Xor.run_xor_clear_and_views \
    MpcRef.Rv32Immediate.imm_i_correct MpcRef.Rv32Immediate.op_imm_logic MpcRef.Rv32Immediate.logic_encoded \
    MpcRef.Rv32Xor.step_write_no_triples MpcRef.Rv32Immediate.decode_logic MpcRef.Rv32Immediate.step_logic_encoded \
    MpcRef.Rv32Immediate.simulate_logic_lane MpcRef.Rv32Immediate.step_logic_clear \
    MpcRef.Rv32Xor.run_loop_linear_suffix MpcRef.Rv32LocalLogic.step_correct \
    MpcRef.Rv32LocalLogic.run_supplied_correct MpcRef.Rv32LocalLogic.run_correct \
    MpcRef.Rv32LocalLogic.classify_eq_some MpcRef.Rv32LocalLogic.classifySchedule_eq_some \
    MpcRef.Rv32LocalLogic.run_classified \
    MpcRef.Rv32MixedLogic.step_correct MpcRef.Rv32MixedLogic.build_trace MpcRef.Rv32MixedLogic.run_correct \
    MpcRef.Rv32MixedLogic.build_reserved_trace MpcRef.Rv32MixedLogic.run_reserved \
    MpcRef.Rv32MixedLogic.classify_eq_some MpcRef.Rv32MixedLogic.classifySchedule_sound \
    MpcRef.Rv32MixedLogic.run_ideal \
    MpcRef.Rv32Pool.ensure_eq MpcRef.Rv32Pool.take_at MpcRef.Rv32Pool.take_end MpcRef.Rv32Pool.suffix_at \
    MpcRef.Rv32Xor.step_write_suffix MpcRef.Rv32Xor.step_decode_error \
    MpcRef.Rv32And.and_regs_private MpcRef.Rv32And.and_regs_private_end MpcRef.Rv32And.and_regs_private_correct \
    MpcRef.Rv32And.and_regs_public_left MpcRef.Rv32And.and_regs_public_right \
    MpcRef.Rv32And.op_reg_and MpcRef.Rv32And.decode_and MpcRef.Rv32And.decode_and_short \
    MpcRef.Rv32And.step_and_private MpcRef.Rv32And.step_and_public MpcRef.Rv32And.step_and_clear \
    MpcRef.Rv32And.step_and_short MpcRef.Rv32And.budget_of_available \
    MpcRef.ByteRange.next_done MpcRef.ByteRange.next_succ \
    MpcRef.Rv32Mask.mask_low32_bytes MpcRef.Rv32Mask.mask_low32_open MpcRef.Rv32Mask.mask_low32_lanes \
    MpcRef.ByteLogic.xor_loop_bytes MpcRef.ByteLogic.and_loop_bytes \
    MpcRef.ByteLogic.xor_bytes MpcRef.ByteLogic.and_bytes MpcRef.ByteLogic.repeat_zero \
    MpcRef.Rv32Public.is_public_eq MpcRef.Rv32Public.is_public_true_iff \
    MpcRef.BeaverBytes.beaver_lanes MpcRef.BeaverBytes.beaver_open_bytes MpcRef.BeaverBytes.beaver_open_low32 \
    MpcRef.DealerBytes.lanes_encode MpcRef.DealerBytes.encoded_valid \
    MpcRef.DealerBytes.encodePool_length MpcRef.DealerBytes.encodePool_valid \
    MpcRef.DealerBytes.beaver_matches MpcRef.DealerBytes.beaver_local_result \
    MpcRef.DealerBytes.incoming_matches MpcRef.DealerBytes.gate_views_coupled \
    MpcRef.Rv32AndView.private_helper_views MpcRef.Rv32AndView.private_step_views \
    MpcRef.Rv32AndView.and_imm_lane MpcRef.Rv32AndView.public_step_replay MpcRef.Rv32AndView.public_step_views \
    MpcRef.Rv32AndView.private_helper_replay MpcRef.Rv32AndView.private_step_replay \
    MpcRef.Rv32AndView.incomingEquiv_apply MpcRef.Rv32AndView.private_step_sampling \
    MpcRef.IdealDealer.observerCoordinates_triple MpcRef.IdealDealer.views_coupled \
    MpcRef.IdealDealer.adaptive_view_simulator MpcRef.IdealDealer.localResults_reconstruct \
    MpcRef.IdealDealer.local_gate_views_coupled \
    MpcRef.ScheduledCircuit.reconstruct MpcRef.ScheduledCircuit.transcriptEquiv_run \
    MpcRef.ScheduledCircuit.views_coupled MpcRef.ScheduledCircuit.replay_correct \
    MpcRef.ScheduledCircuit.simulate_outputs
