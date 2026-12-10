module

public import SpectralRegularisation.Implementation.FastL1PhasePreparationWork

@[expose] public section

/-! One complete fixed physical quadrant phase from ordinary metadata
and raw paired source words. The two canonical scenes and empty tree
are produced by executed generation/sort/construction; none is an input.
Its arbitrary baseline words are updated at their original labels. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1PhaseRoot
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1TreeParentLoopData NLAFastL1TreeMeaning NLAFastL1SweepSourceModel
  NLAFastL1GeneratedPointMath NLAFastL1SweepCandidates NLAFastL1SweepOutputMath
  NLAFastL1PhysicalComponentCaller NLAFastL1PhaseProgram NLAFastL1PhaseData
  NLAFastL1PhaseTransitions NLAFastL1PhaseFrames NLAFastL1PhasePreparation

theorem phase_clock_bound (n D P ticks : ℕ)
    (hTime : ticks ≤ 224*n*D+14*D+168*n+100*P+121) (hPower : P ≤ 2*n) :
    ticks ≤ 1000*(n+1)*(D+1) := by
  have hExpand : 1000*(n+1)*(D+1)=1000*(n*D)+1000*n+1000*D+1000:=by ring
  simp only [Nat.mul_assoc] at hTime
  rw [hExpand]
  omega

theorem phaseProgram_correct (a b : Bool) (n source output D : ℕ) (original : ℕ → ℝ)
    (s : MachineState) (hp : s.pc=0) (hParams : Params n source output D s)
    (hSize : n ≤ 2^D) (hPower : 2^D ≤ 2*n) (hSpan : source+2*n ≤ output)
    (hWords : ∀ i,i<2*n → s.memory (source+i)=original (source+i)) :
    ∃ ticks final,execute (phaseProgram a b) ticks s=some final ∧ Halted (phaseProgram a b) final ∧
      (∀ q,q<n → Result (score original source (reflectionSign a) (reflectionSign b))
        (fun j=>s.memory (output+j)) (candidates n source original (reflectionSign a) (reflectionSign b))
        q (final.memory (output+q))) ∧
      (∀ x,x<output ∨ output+128*n ≤ x → final.memory x=s.memory x) ∧
      (∀ r,KeptIndex r → final.indices r=s.indices r) ∧
      (∀ r,24 ≤ r → final.registers r=s.registers r) ∧
      ticks ≤ 224*n*D+14*D+168*n+100*2^D+121 ∧ ticks ≤ 1000*(n+1)*(D+1) := by
  let sx:=reflectionSign a
  let sy:=reflectionSign b
  let xs:=sortedRows true n source original sx sy
  let ys:=sortedRows false n source original sx sy
  obtain ⟨tp,p,hPrep,hPC,hParamsP,hReadP,hPointer,hBoundP,hEmptyP,hFrameP,hX,hY,htp⟩:=
    preparation_correct a b n source output D s hp hParams hSize hPower hSpan
  have hRows (mode : Bool) : sortedRows mode n source s.memory sx sy=sortedRows mode n source original sx sy:=by
    unfold sortedRows
    rw [rows_congr mode n source original s.memory sx sy hWords]
  have hRead : ReadsRows p.memory (p.indices 114352) xs:=by
    change ReadsRows p.memory (p.indices 114352) (sortedRows true n source original sx sy)
    rw [←hRows true]
    exact hReadP
  have hBound : Boundaries (2^D) ys (output+7*n) 0 p.memory:=by
    change Boundaries (2^D) (sortedRows false n source original sx sy) (output+7*n) 0 p.memory
    rw [←hRows false]
    exact hBoundP
  obtain ⟨xLabels,yLabels,hModel⟩:=generatedModel_exists n source original sx sy
  let ready:=run sweepArgs p
  have hArgs:=sweep_args_execute a b p hPC
  have hAF:=args_frame sweepArgs (Or.inr (Or.inr (Or.inr rfl))) n output p
  have hInputs:=sweep_args_values n source output D p hParamsP
  have hReadyPC : ready.pc=(beforeSweep a b).length:=by simp [ready,run_pc,sweepArgs,hPC,beforeSweep_length]
  have hReadReady : ReadsRows ready.memory (p.indices 114352) xs:=by simpa only [ready,run_memory] using hRead
  have hBoundReady : Boundaries (2^D) ys (output+7*n) 0 ready.memory:=by simpa only [ready,run_memory] using hBound
  have hFull : Full D n (output+7*n) yLabels (score original source sx sy) ∅ ready.memory:=
    full_empty D n (output+7*n) yLabels (score original source sx sy) ready.memory
      (by simpa only [ready,run_memory] using hEmptyP (score original source sx sy))
  have hSepXT : p.indices 114352+3*n ≤ output+7*n ∨ output+7*n+9*(2*2^D-1) ≤ p.indices 114352:=by
    rcases hPointer with hPointer|hPointer <;> rw [hPointer] <;> omega
  have hSepOX : output+n ≤ p.indices 114352 ∨ p.indices 114352+3*n ≤ output:=by
    rcases hPointer with hPointer|hPointer <;> rw [hPointer] <;> omega
  obtain ⟨ts,result,hSweep,hFetch,hResults,hOutside,hI,hR,hTwenty,hTwentyOne,hTwentyTwo,hts⟩:=
    sweep_in_caller (beforeSweep a b) [.halt] (.copy 0 0 508) n (p.indices 114352) output (output+7*n) D source
      original sx sy xs ys xLabels yLabels ready hReadyPC hModel hInputs hReadReady hBoundReady hFull hSize
      hSepXT (Or.inl (by omega)) hSepOX
  rw [←sweep_embed a b] at hSweep hFetch
  have hReturn:=return_execute a b 508 result hFetch
  let final : MachineState:={result with pc:=508}
  have hClock : tp+7+ts+1 ≤ 224*n*D+14*D+168*n+100*2^D+121:=by
    calc
      tp+7+ts+1 ≤ (2*(D*(64*n+7))+50*n+100*2^D+103)+7+(n*(96*D+118)+10)+1:=by omega
      _ = 224*n*D+14*D+168*n+100*2^D+121:=by ring
  refine ⟨tp+7+ts+1,final,?_,halted a b _ rfl,?_,?_,?_,?_,hClock,?_⟩
  · rw [show tp+7+ts+1=tp+(7+(ts+1)) by omega,execute_add,hPrep,Option.bind_some,
      execute_add,hArgs,Option.bind_some,execute_add,hSweep,Option.bind_some]
    exact hReturn
  · intro q hq
    have hBase : ready.memory (output+q)=s.memory (output+q):=
      (congrFun (run_memory sweepArgs p) (output+q)).trans (scratch_output hFrameP q hq)
    simpa only [Result,hBase] using hResults q hq
  · intro x hx
    exact (hOutside x (by omega) (by omega)).trans
      ((congrFun (run_memory sweepArgs p) x).trans (hFrameP.memory x (by omega)))
  · intro r hr
    exact (sweep_index_frame ready result hI r hr).trans ((hAF.indices r hr).trans (hFrameP.indices r hr))
  · intro r hr
    exact (hR r hr).trans ((hAF.registers r hr).trans (hFrameP.registers r hr))
  · exact phase_clock_bound n D (2^D) (tp+7+ts+1) hClock hPower

end NLAFastL1PhaseRoot
end
