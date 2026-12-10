module

public import SpectralRegularisation.Implementation.FastL1PhaseTransitionsWork
public import SpectralRegularisation.Implementation.FastL1PhaseFramesWork

@[expose] public section

/-! Both physical record-generation/sort stages, with exact canonical
records from the original paired coordinates and original labels.
All source-word equivalences follow from ordinary span frames. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1PhaseRecordStage
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1RecordGenerateMath NLAFastL1RecordGenerateRoot NLAFastL1RecordMergeSortRoot
  NLAFastL1PhaseProgram NLAFastL1PhaseData NLAFastL1PhaseTransitions NLAFastL1PhaseFrames

theorem generate_sort_stage (mode a b : Bool) (n source output D : ℕ) (original : ℕ → ℝ)
    (sx sy : ℝ) (s : MachineState) (hp : s.pc=if mode then 213 else 5)
    (hParams : Params n source output D s) (hSize : n ≤ 2^D) (hSpan : source+2*n ≤ output)
    (hWords : ∀ i,i<2*n → s.memory (source+i)=original (source+i))
    (hN : s.indices 114800=n) (hSource : s.indices 114801=source)
    (hDestination : s.indices 114802=output+n) (hX : s.registers 20=sx) (hY : s.registers 21=sy) :
    ∃ ticks final,execute (phaseProgram a b) ticks s=some final ∧ final.pc=(if mode then 323 else 115) ∧
      Params n source output D final ∧
      ReadsRows final.memory (final.indices 114352) (sortedRows mode n source original sx sy) ∧
      (final.indices 114352=output+n ∨ final.indices 114352=output+4*n) ∧
      ScratchFrame n output s final ∧
      (∀ x,(x<output+n ∨ output+n+3*n ≤ x) →
        (x<output+4*n ∨ output+4*n+3*n ≤ x) → final.memory x=s.memory x) ∧
      final.registers 20=sx ∧ final.registers 21=sy ∧
      ticks ≤ D*(64*n+7)+18*n+22 := by
  let genBefore:=if mode then beforeGenX a b else phaseHeader a b
  let genAfter:=if mode then afterGenX else afterGenY
  let genNext : ℕ:=if mode then 241 else 33
  have hGenProgram : phaseProgram a b=embedProgram genBefore
      (NLAFastL1RecordGenerateMachine.generateProgram mode) genAfter (.copy 0 0 genNext):=by
    cases mode
    · exact genY_embed a b
    · exact genX_embed a b
  have hGenPC : s.pc=genBefore.length:=by
    cases mode <;> simpa [genBefore,header_length,beforeGenX_length] using hp
  obtain ⟨tg,g,hGen,hGenFetch,hGenRead,hGenMem,hSourceWords,hGenOut,hGenI,hGenR,htg⟩:=
    generate_in_caller genBefore genAfter (.copy 0 0 genNext) mode n source (output+n) sx sy s hGenPC
      hN hSource hDestination hX hY (Or.inr (by omega))
  rw [←hGenProgram] at hGen hGenFetch
  have hGenReturn:=return_execute a b genNext g hGenFetch
  let gr : MachineState:={g with pc:=genNext}
  have hGF : ScratchFrame n output s gr:=generate_frame n output s gr hGenOut hGenI hGenR
  have hGP : Params n source output D gr:=params_frame hParams hGF.indices
  let ready:=run sortArgs gr
  have hArgs : execute (phaseProgram a b) 3 gr=some ready:=by
    cases mode
    · exact sortY_args_execute a b gr rfl
    · exact sortX_args_execute a b gr rfl
  have hAF:=args_frame sortArgs (Or.inr (Or.inl rfl)) n output gr
  have hReadyParams : Params n source output D ready:=params_frame hGP hAF.indices
  have hSortValues:=sort_args_values n source output D gr hGP
  have hRows : ((List.range n).map (makeRecord mode s.memory source sx sy))=rows mode n source original sx sy:=
    rows_congr mode n source original s.memory sx sy hWords
  have hRead : ReadsRows ready.memory (output+n) (rows mode n source original sx sy):=by
    rw [←hRows]
    simpa only [ready,run_memory,gr] using hGenRead
  let sortBefore:=if mode then beforeSortX a b else beforeSortY a b
  let sortAfter:=if mode then afterSortX else afterSortY
  let sortNext : ℕ:=if mode then 323 else 115
  have hSortProgram : phaseProgram a b=embedProgram sortBefore NLAFastL1RecordMergeSortProgram.sortProgram
      sortAfter (.copy 0 0 sortNext):=by
    cases mode
    · exact sortY_embed a b
    · exact sortX_embed a b
  have hSortPC : ready.pc=sortBefore.length:=by
    cases mode <;> simp [ready,run_pc,sortArgs,gr,genNext,sortBefore,beforeSortX_length,beforeSortY_length]
  obtain ⟨ts,result,hSort,hSortFetch,hReadF,hPointer,hSortOut,hSortI,hSortR,hts⟩:=
    sort_in_caller sortBefore sortAfter (.copy 0 0 sortNext) (output+n) (output+4*n)
      (rows mode n source original sx sy) ready hSortPC
      (by simpa only [rows_length] using hSortValues.1) hSortValues.2.1 hSortValues.2.2 hRead
      (Or.inr (by rw [rows_length];omega))
  rw [←hSortProgram] at hSort hSortFetch
  have hSortReturn:=return_execute a b sortNext result hSortFetch
  let final : MachineState:={result with pc:=sortNext}
  have hSF : ScratchFrame n output ready final:=sort_frame n output ready final
    (by simpa only [rows_length] using hSortOut) hSortI hSortR
  have hFrame : ScratchFrame n output s final:=scratch_trans hGF (scratch_trans hAF hSF)
  have hClock : ts ≤ D*(64*n+7)+7:=by
    have hLog : Nat.clog 2 n ≤ D:=(Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr hSize
    have ht : ts ≤ Nat.clog 2 n*(64*n+7)+7:=by simpa only [rows_length] using hts
    exact ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (64*n+7) hLog) 7)
  refine ⟨tg+1+3+ts+1,final,?_,rfl,params_frame hParams hFrame.indices,hReadF,hPointer,hFrame,?_,?_,?_,by omega⟩
  · rw [show tg+1+3+ts+1=tg+(1+(3+(ts+1))) by omega,execute_add,hGen,Option.bind_some,
      execute_add,hGenReturn,Option.bind_some,execute_add,hArgs,Option.bind_some,
      execute_add,hSort,Option.bind_some]
    exact hSortReturn
  · intro x hA hB
    exact (hSortOut x (by simpa only [rows_length] using hA) (by simpa only [rows_length] using hB)).trans
      ((congrFun (run_memory sortArgs gr) x).trans (hGenOut x hA))
  · exact (hSortR 20 (by omega)).trans ((congrFun (run_reals sortArgs gr) 20).trans ((hGenR 20 (by omega)).trans hX))
  · exact (hSortR 21 (by omega)).trans ((congrFun (run_reals sortArgs gr) 21).trans ((hGenR 21 (by omega)).trans hY))

end NLAFastL1PhaseRecordStage
end
