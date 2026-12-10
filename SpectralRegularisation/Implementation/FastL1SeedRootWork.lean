module

public import SpectralRegularisation.Implementation.FastL1SeedLoopWork

@[expose] public section

/-! Complete scalar-distance initialization from only ordinary paired
source/output spans. It supplies the attained starting values required
by the four checked quadrant minimum updates. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SeedRoot
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1SeedMachine NLAFastL1SeedData NLAFastL1SeedLoop

theorem seedProgram_correct (n source output : ℕ) (s : MachineState) (hp : s.pc=0)
    (hn : 2 ≤ n) (hN : s.indices 114379=n) (hSource : s.indices 114001=source)
    (hOutput : s.indices 114300=output) (hSep : output+n ≤ source ∨ source+2*n ≤ output) :
    ∃ ticks final,execute seedProgram ticks s=some final ∧ Halted seedProgram final ∧
      (∀ q,q<n → final.memory (output+q)=seed s.memory source q) ∧
      (∀ q,q<n → ∃ j,j<n ∧ j≠q ∧ final.memory (output+q)=NLAFastL1Nearest.distance s.memory source q j) ∧
      (∀ a,a<output ∨ output+n ≤ a → final.memory a=s.memory a) ∧
      (∀ i,i<114820 ∨ 114828 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,9 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 20*n+8 := by
  let ready:=setupState s
  have hMem : ready.memory=s.memory:=by simp [ready,setupState,run_memory]
  have hData : Data n source output 0 s.memory ready:=by
    refine {
      count:=?_
      source_ptr:=?_
      output_base:=?_
      position:=?_
      source_cur:=?_
      output_cur:=?_
      zero:=?_
      one:=?_
      two:=?_
      real_zero:=?_
      bound:=by omega
      source_words:=?_}
    all_goals first
      | (intro a ha;rw [hMem])
      | simp [ready,setupState,setupAssignments,run,applyAssignment,destination,value,hN,hSource,hOutput]
  obtain ⟨t,final,hRest,hHalt,hFinal,hValues,hOutside,hI,hR,ht⟩:=
    seed_suffix_correct n n source output 0 s.memory ready (by omega) rfl hData hn hSep
  have hSetupI : ∀ i,i<114820 ∨ 114828 ≤ i → ready.indices i=s.indices i:=by
    intro i hi
    exact run_index_outside setupAssignments s i (by
      intro a ha
      simp [setupAssignments] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [destination] <;> omega)
  have hSetupR : ∀ i,9 ≤ i → ready.registers i=s.registers i:=by
    intro i hi
    simp [ready,setupState,Function.update_of_ne (show i≠8 by omega),run_reals]
  refine ⟨7+t,final,?_,hHalt,fun q hq=>hValues q (by omega) hq,?_,?_,?_,?_,by omega⟩
  · rw [execute_add,setup_execute s hp,Option.bind_some];exact hRest
  · intro q hq
    exact ⟨other q,(other_valid n q hn hq).1,(other_valid n q hn hq).2,hValues q (by omega) hq⟩
  · intro a ha
    exact (hOutside a (by omega)).trans (congrFun hMem a)
  · intro i hi
    exact (hI i hi).trans (hSetupI i hi)
  · intro i hi
    exact (hR i hi).trans (hSetupR i hi)

end NLAFastL1SeedRoot
end
