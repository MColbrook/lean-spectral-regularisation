module

public import SpectralRegularisation.Implementation.FastL1TreeLeafLoopStepWork

@[expose] public section

/-! Actual linear valid-leaf loop. Each record uses one guard and the
thirteen-instruction executed copy/advance step; the final guard is charged. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeLeafLoop
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeLeafMemory
  NLAFastL1TreeLeafLoopProgram NLAFastL1TreeLeafLoopData NLAFastL1TreeLeafLoopStep

theorem leaf_suffix_correct (xs : List Record) (source destination j : ℕ)
    (s : MachineState) (hp : s.pc=9) (h : Data xs source destination j s)
    (hSep : destination+9*xs.length ≤ source ∨ source+3*xs.length ≤ destination) :
    ∃ ticks final,execute leafLoopProgram ticks s=some final ∧ Halted leafLoopProgram final ∧
      final.pc=23 ∧ final.memory=writeLeaves s.memory destination xs ∧ ticks ≤ 14*xs.length+1 := by
  induction xs generalizing source destination j s with
  | nil =>
    have hDone : ¬s.indices 114488<s.indices 114480:=by
      rw [h.counter,h.count];simp
    exact ⟨1,{s with pc:=23},guard_false s hp hDone,halted _ rfl,rfl,rfl,by simp⟩
  | cons r rs ih =>
    have hMore : s.indices 114488<s.indices 114480:=by
      rw [h.counter,h.count];simp only [List.length_cons];omega
    have hGuard:=guard_true s hp hMore
    obtain ⟨c,hStep,hpc,hData,hMem⟩:=leaf_step r rs source destination j
      {s with pc:=10} rfl (data_pc h 10) hSep
    obtain ⟨t,final,hRest,hHalt,hFinalPc,hMemory,hTime⟩:=
      ih (source+3) (destination+9) (j+1) c hpc hData (by
        simp only [List.length_cons] at hSep
        omega)
    refine ⟨1+13+t,final,?_,hHalt,hFinalPc,?_,?_⟩
    · rw [show 1+13+t=1+(13+t) by omega,execute_add,hGuard,Option.bind_some,
        execute_add,hStep,Option.bind_some]
      exact hRest
    · rw [hMem] at hMemory
      exact hMemory
    · simp only [List.length_cons]
      omega

end NLAFastL1TreeLeafLoop
end
