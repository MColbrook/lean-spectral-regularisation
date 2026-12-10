module

public import SpectralRegularisation.Implementation.RootRecursiveCoreControlWork

@[expose] public section

/-! Actual finite return routing for phases0,1,2,3 of the single root code.
The three guards materialize their own constants. They execute two, four or
six instructions and preserve every memory word, real register and Nat index
other than33524. Phase0 reaches the only halt; the others reach the fixed
derivative/first-factor/outer-factor return labels. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursiveReturnRouter
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootRecursiveCoreProgram NLARootRecursiveCoreControl

def returnStage (phase : ℕ) : ℕ :=
  if phase=0 then 23 else if phase=1 then 7 else if phase=2 then 12 else 15

theorem route_correct (radix power phase : ℕ) (hPhase : phase<4)
    (initial : MachineState) (hpc : initial.pc=label radix power 20)
    (hValue : initial.indices 33000=phase) :
    ∃ ticks final,execute (NLARootRecursiveCoreProgram.coreProgram radix power) ticks initial=some final ∧
      ticks≤6 ∧ final.pc=label radix power (returnStage phase) ∧
      final.indices 33000=phase ∧ final.memory=initial.memory ∧ final.registers=initial.registers ∧
      (∀ i,i≠33524 → final.indices i=initial.indices i) := by
  let a:=branched initial 33000 1 (label radix power 23) (label radix power 21)
  have hA:=top_phase_guard radix power initial hpc
  have hAPhase : a.indices 33000=phase := by simp [a,branched,hValue]
  obtain ⟨hAMem,hAReal,hAIndex⟩:=branched_frames initial 33000 1 (label radix power 23) (label radix power 21)
  by_cases h0 : phase=0
  · refine ⟨2,a,hA,by decide,?_,hAPhase,hAMem,hAReal,hAIndex⟩
    simp [a,branched,hValue,h0,returnStage]
  have hAPc : a.pc=label radix power 21 := by
    simp [a,branched,hValue,show ¬phase<1 by omega]
  let b:=branched a 33000 2 (label radix power 7) (label radix power 22)
  have hB:=derivative_phase_guard radix power a hAPc
  have hAB : execute (NLARootRecursiveCoreProgram.coreProgram radix power) 4 initial=some b := by
    rw [show 4=2+2 from rfl,execute_add,hA,Option.bind_some];exact hB
  have hBPhase : b.indices 33000=phase := by simp [b,branched,hAPhase]
  obtain ⟨hBMem,hBReal,hBIndex⟩:=branched_frames a 33000 2 (label radix power 7) (label radix power 22)
  by_cases h1 : phase=1
  · refine ⟨4,b,hAB,by decide,?_,hBPhase,hBMem.trans hAMem,hBReal.trans hAReal,?_⟩
    · simp [b,branched,hAPhase,h1,returnStage]
    · intro i hi;exact (hBIndex i hi).trans (hAIndex i hi)
  have hBPc : b.pc=label radix power 22 := by
    simp [b,branched,hAPhase,show ¬phase<2 by omega]
  let c:=branched b 33000 3 (label radix power 12) (label radix power 15)
  have hC:=factor_phase_guard radix power b hBPc
  have hABC : execute (NLARootRecursiveCoreProgram.coreProgram radix power) 6 initial=some c := by
    rw [show 6=4+2 from rfl,execute_add,hAB,Option.bind_some];exact hC
  obtain ⟨hCMem,hCReal,hCIndex⟩:=branched_frames b 33000 3 (label radix power 12) (label radix power 15)
  refine ⟨6,c,hABC,le_rfl,?_,?_,hCMem.trans (hBMem.trans hAMem),
    hCReal.trans (hBReal.trans hAReal),?_⟩
  · by_cases h2 : phase=2
    · simp [c,branched,hBPhase,h2,returnStage]
    · have h3 : phase=3 := by omega
      simp [c,branched,hBPhase,h3,returnStage]
  · simp [c,branched,hBPhase]
  · intro i hi;exact (hCIndex i hi).trans ((hBIndex i hi).trans (hAIndex i hi))

end NLARootRecursiveReturnRouter
end
