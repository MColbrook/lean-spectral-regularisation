module

public import SpectralRegularisation.Implementation.FastL1SeedDataWork

@[expose] public section

/-! Actual fixed seed-loop termination, attained original-label values,
linear clock and full caller frames. Every guard is charged. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SeedLoop
open DeterministicSpectralRegularisation NLAFastL1SeedMachine NLAFastL1SeedData

theorem seed_suffix_correct (remaining n source output j : ℕ) (original : ℕ → ℝ)
    (s : MachineState) (hTotal : j+remaining=n) (hp : s.pc=7)
    (h : Data n source output j original s) (hn : 2 ≤ n)
    (hSep : output+n ≤ source ∨ source+2*n ≤ output) :
    ∃ ticks final,execute seedProgram ticks s=some final ∧ Halted seedProgram final ∧
      Data n source output n original final ∧
      (∀ q,j ≤ q → q<n → final.memory (output+q)=seed original source q) ∧
      (∀ a,a<output+j ∨ output+n ≤ a → final.memory a=s.memory a) ∧
      (∀ i,i<114820 ∨ 114828 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,9 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 20*remaining+1 := by
  induction remaining generalizing j s with
  | zero =>
    have hEq : j=n:=by omega
    subst j
    have hStop : ¬s.indices 114820<s.indices 114379:=by rw [h.position,h.count];omega
    refine ⟨1,{s with pc:=30},guard_false s hp hStop,halted _ rfl,data_pc h 30,?_,?_,?_,?_,by omega⟩
    · intro q hq hqn;omega
    · intro a ha;rfl
    · intro i hi;rfl
    · intro i hi;rfl
  | succ remaining ih =>
    have hj : j<n:=by omega
    have hGuard : s.indices 114820<s.indices 114379:=by rw [h.position,h.count];exact hj
    have hBody : execute seedProgram 19 {s with pc:=8}=some (rowState s):=
      body_execute _ rfl h.zero h.one h.two h.real_zero
    have hStep : execute seedProgram 20 s=some (rowState s):=by
      rw [show 20=1+19 by omega,execute_add,guard_true s hp hGuard,Option.bind_some]
      exact hBody
    have hNext:=step_data n source output j original s h hn hj hSep
    obtain ⟨tr,final,hRest,hHalt,hData,hValues,hOutside,hI,hR,ht⟩:=
      ih (j+1) (rowState s) (by omega) rfl hNext
    have hMem:=step_memory n source output j original s h hn hj
    refine ⟨20+tr,final,?_,hHalt,hData,?_,?_,?_,?_,by omega⟩
    · rw [execute_add,hStep,Option.bind_some];exact hRest
    · intro q hLow hHigh
      by_cases hEq : q=j
      · subst q
        rw [hOutside (output+j) (Or.inl (by omega)),hMem]
        simp
      · exact hValues q (by omega) hHigh
    · intro a ha
      rw [hOutside a (by omega),hMem,Function.update_of_ne (show a≠output+j by omega)]
    · intro i hi
      exact (hI i hi).trans (row_indices s i hi)
    · intro i hi
      exact (hR i hi).trans (row_registers s i hi)

end NLAFastL1SeedLoop
end
