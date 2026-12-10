module

public import SpectralRegularisation.Implementation.FastL1PhaseRecordStageWork
public import SpectralRegularisation.Implementation.FastL1PhaseConstructorStageWork

@[expose] public section

/-! Full physical preparation: generate/sort Y, construct the complete
empty tree, then generate/sort X in the reused two buffers. Its canonical
lists are tied to original raw coordinates by executed memory frames. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1PhasePreparation
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1TopTwoCellData NLAFastL1TreeParentLoopData NLAFastL1SweepArenaFrame
  NLAFastL1GeneratedPointMath NLAFastL1PhaseProgram NLAFastL1PhaseData NLAFastL1PhaseTransitions
  NLAFastL1PhaseRecordStage NLAFastL1PhaseConstructorStage

theorem preparation_correct (a b : Bool) (n source output D : ℕ) (s : MachineState)
    (hp : s.pc=0) (hParams : Params n source output D s) (hSize : n ≤ 2^D)
    (hPower : 2^D ≤ 2*n) (hSpan : source+2*n ≤ output) :
    ∃ ticks final,execute (phaseProgram a b) ticks s=some final ∧ final.pc=323 ∧
      Params n source output D final ∧
      ReadsRows final.memory (final.indices 114352)
        (sortedRows true n source s.memory (reflectionSign a) (reflectionSign b)) ∧
      (final.indices 114352=output+n ∨ final.indices 114352=output+4*n) ∧
      Boundaries (2^D) (sortedRows false n source s.memory (reflectionSign a) (reflectionSign b))
        (output+7*n) 0 final.memory ∧
      (∀ (f : ℕ → ℝ) i,i<2*2^D-1 → Cell final.memory (output+7*n+9*i) f none none) ∧
      ScratchFrame n output s final ∧ final.registers 20=reflectionSign a ∧ final.registers 21=reflectionSign b ∧
      ticks ≤ 2*(D*(64*n+7))+50*n+100*2^D+103 := by
  let sx:=reflectionSign a
  let sy:=reflectionSign b
  let ys:=sortedRows false n source s.memory sx sy
  let head:=headerState a b s
  obtain ⟨hHeadParams,hHeadN,hHeadSource,hHeadDestination,hHeadX,hHeadY,hHeadPC,hHeadFrame⟩:=
    header_values a b n source output D s hParams
  have hHeadWords : ∀ i,i<2*n → head.memory (source+i)=s.memory (source+i):=by
    intro i hi
    exact congrFun (show head.memory=s.memory by simp [head,headerState,signState,run_memory]) _
  obtain ⟨ty,y,hYExec,hYPC,hYParams,hYRead,hYPointer,hYFrame,hYOutside,hYX,hYY,hty⟩:=
    generate_sort_stage false a b n source output D s.memory sx sy head hHeadPC hHeadParams hSize hSpan
      hHeadWords hHeadN hHeadSource hHeadDestination hHeadX hHeadY
  obtain ⟨tc,c,hCExec,hCPC,hCParams,hBound,hEmpty,hCFrame,hCX,hCY,htc⟩:=
    construct_stage a b n source output D ys y hYPC hYParams
      (sortedRows_length false n source s.memory sx sy) hSize hPower hYRead hYPointer
  let ready:=run genArgs c
  have hGXArgs:=genX_args_execute a b c hCPC
  have hAF:=args_frame genArgs (Or.inl rfl) n output c
  have hReadyParams : Params n source output D ready:=params_frame hCParams hAF.indices
  have hGValues:=gen_args_values n source output D c hCParams
  have hReadyPC : ready.pc=213:=by simp [ready,run_pc,genArgs,hCPC]
  have hReadyX : ready.registers 20=sx:=
    (congrFun (run_reals genArgs c) 20).trans (hCX.trans hYX)
  have hReadyY : ready.registers 21=sy:=
    (congrFun (run_reals genArgs c) 21).trans (hCY.trans hYY)
  have hBeforeFrame : ScratchFrame n output s ready:=
    scratch_trans hHeadFrame (scratch_trans hYFrame (scratch_trans hCFrame hAF))
  have hReadyWords:=scratch_source hBeforeFrame hSpan
  obtain ⟨tx,final,hXExec,hXPC,hXParams,hXRead,hXPointer,hXFrame,hXOutside,hXX,hXY,htx⟩:=
    generate_sort_stage true a b n source output D s.memory sx sy ready hReadyPC hReadyParams hSize hSpan
      hReadyWords hGValues.1 hGValues.2.1 hGValues.2.2 hReadyX hReadyY
  have hTreeAgree : ∀ x,output+7*n ≤ x → x<output+7*n+9*(2*2^D-1) → final.memory x=c.memory x:=by
    intro x hLow hHigh
    exact (hXOutside x (Or.inr (by omega)) (Or.inr (by omega))).trans (congrFun (run_memory genArgs c) x)
  have hBoundFinal:=boundaries_frame (2^D) (output+7*n) ys c.memory final.memory hBound hTreeAgree
  have hEmptyFinal : ∀ (f : ℕ → ℝ) i,i<2*2^D-1 → Cell final.memory (output+7*n+9*i) f none none:=by
    intro f i hi
    exact cell_frame (2^D) (output+7*n) i c.memory final.memory f none none hi (hEmpty f i hi) hTreeAgree
  refine ⟨5+ty+tc+3+tx,final,?_,hXPC,hXParams,hXRead,hXPointer,hBoundFinal,hEmptyFinal,
    scratch_trans hBeforeFrame hXFrame,hXX,hXY,by omega⟩
  rw [show 5+ty+tc+3+tx=5+(ty+(tc+(3+tx))) by omega,execute_add,header_execute a b s hp,Option.bind_some,
    execute_add,hYExec,Option.bind_some,execute_add,hCExec,Option.bind_some,execute_add,hGXArgs,Option.bind_some]
  exact hXExec

end NLAFastL1PhasePreparation
end
