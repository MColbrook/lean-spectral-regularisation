module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Charged minimal fresh frontier from the two actual output pointers/counts.
No memory is cleared or written. No span or precomputed maximum is input. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryReserve
open DeterministicSpectralRegularisation

def innerEnd (s : MachineState) : ℕ := s.indices 16+s.indices 32042*2
def outerEnd (s : MachineState) : ℕ := s.indices 17+s.indices 32043*2
def frontier (s : MachineState) : ℕ := max (max (s.indices 18) (innerEnd s)) (outerEnd s)
def clock (s : MachineState) : ℕ := 10+
  (if s.indices 18 < innerEnd s then 1 else 0)+
  (if max (s.indices 18) (innerEnd s)<outerEnd s then 1 else 0)

def reserveProgram : Program := [
  .indexLiteral 32035 0 1,.indexLiteral 32036 2 2,
  .indexMul 32037 32042 32036 3,.indexAdd 32037 16 32037 4,
  .indexMul 32038 32043 32036 5,.indexAdd 32038 17 32038 6,
  .indexBranchLT 18 32037 7 8,.indexAdd 18 32037 32035 8,
  .indexBranchLT 18 32038 9 10,.indexAdd 18 32038 32035 10,
  .indexAdd 32003 18 32035 11,.indexAdd 32044 18 32035 12,.halt]

def reserveState (s : MachineState) : MachineState :=
  {s with pc:=12,indices:=(Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update
      s.indices 32035 0) 32036 2) 32037 (innerEnd s)) 32038 (outerEnd s))
      18 (frontier s)) 32003 (frontier s)) 32044 (frontier s))}

theorem reserve_execution_both (s : MachineState) (hpc : s.pc=0)
    (hF : s.indices 18 < innerEnd s) (hG : innerEnd s < outerEnd s) :
    execute reserveProgram 12 s=some (reserveState s) := by
  have hFirst : max (s.indices 18) (innerEnd s)=innerEnd s := max_eq_right (le_of_lt hF)
  have hLast : max (innerEnd s) (outerEnd s)=outerEnd s := max_eq_right (le_of_lt hG)
  dsimp only [innerEnd,outerEnd] at hF hG hFirst hLast
  simp [frontier,hFirst,hLast,reserveProgram,reserveState,innerEnd,outerEnd,
    execute,step,hpc,hF,hG,Function.update_apply]

theorem reserve_execution_inner (s : MachineState) (hpc : s.pc=0)
    (hF : s.indices 18 < innerEnd s) (hG : ¬innerEnd s < outerEnd s) :
    execute reserveProgram 11 s=some (reserveState s) := by
  have hFirst : max (s.indices 18) (innerEnd s)=innerEnd s := max_eq_right (le_of_lt hF)
  have hLast : max (innerEnd s) (outerEnd s)=innerEnd s := max_eq_left (le_of_not_gt hG)
  dsimp only [innerEnd,outerEnd] at hF hG hFirst hLast
  simp [frontier,hFirst,hLast,reserveProgram,reserveState,innerEnd,outerEnd,
    execute,step,hpc,hF,hG,Function.update_apply]

theorem reserve_execution_outer (s : MachineState) (hpc : s.pc=0)
    (hF : ¬s.indices 18 < innerEnd s) (hG : s.indices 18 < outerEnd s) :
    execute reserveProgram 11 s=some (reserveState s) := by
  have hFirst : max (s.indices 18) (innerEnd s)=s.indices 18 := max_eq_left (le_of_not_gt hF)
  have hLast : max (s.indices 18) (outerEnd s)=outerEnd s := max_eq_right (le_of_lt hG)
  dsimp only [innerEnd,outerEnd] at hF hG hFirst hLast
  simp [frontier,hFirst,hLast,reserveProgram,reserveState,innerEnd,outerEnd,
    execute,step,hpc,hF,hG,Function.update_apply]

theorem reserve_execution_neither (s : MachineState) (hpc : s.pc=0)
    (hF : ¬s.indices 18 < innerEnd s) (hG : ¬s.indices 18 < outerEnd s) :
    execute reserveProgram 10 s=some (reserveState s) := by
  have hFirst : max (s.indices 18) (innerEnd s)=s.indices 18 := max_eq_left (le_of_not_gt hF)
  have hLast : max (s.indices 18) (outerEnd s)=s.indices 18 := max_eq_left (le_of_not_gt hG)
  dsimp only [innerEnd,outerEnd] at hF hG hFirst hLast
  simp [frontier,hFirst,hLast,reserveProgram,reserveState,innerEnd,outerEnd,
    execute,step,hpc,hF,hG,Function.update_apply]
  funext i
  by_cases hi : i=18
  · subst i;simp
  · simp [Function.update_apply,hi]


theorem reserve_execution (s : MachineState) (hpc : s.pc=0) :
    execute reserveProgram (clock s) s=some (reserveState s) := by
  by_cases hF : s.indices 18 < innerEnd s
  · have hFirst : max (s.indices 18) (innerEnd s)=innerEnd s := max_eq_right (le_of_lt hF)
    by_cases hG : innerEnd s < outerEnd s
    · rw [show clock s=12 by simp [clock,hFirst,hF,hG]]
      exact reserve_execution_both s hpc hF hG
    · rw [show clock s=11 by simp [clock,hFirst,hF,hG]]
      exact reserve_execution_inner s hpc hF hG
  · have hFirst : max (s.indices 18) (innerEnd s)=s.indices 18 := max_eq_left (le_of_not_gt hF)
    by_cases hG : s.indices 18 < outerEnd s
    · rw [show clock s=11 by simp [clock,hFirst,hF,hG]]
      exact reserve_execution_outer s hpc hF hG
    · rw [show clock s=10 by simp [clock,hFirst,hF,hG]]
      exact reserve_execution_neither s hpc hF hG

theorem reserveProgram_correct (s : MachineState) (hpc : s.pc=0) :
    ∃ ticks final,execute reserveProgram ticks s=some final ∧ Halted reserveProgram final ∧
      ticks ≤ 12 ∧ final.indices 18=frontier s ∧ final.indices 32003=final.indices 18 ∧
      final.indices 32044=final.indices 18 ∧ s.indices 18 ≤ final.indices 18 ∧
      final.indices 16+2*final.indices 32042 ≤ final.indices 18 ∧
      final.indices 17+2*final.indices 32043 ≤ final.indices 18 ∧
      final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ i,i∉[18,32003,32035,32036,32037,32038,32044] → final.indices i=s.indices i) := by
  refine ⟨clock s,reserveState s,reserve_execution s hpc,?_,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,?_⟩
  · rfl
  · unfold clock;split_ifs <;> omega
  · simp [reserveState]
  · simp [reserveState]
  · simp [reserveState]
  · simpa [reserveState,frontier] using (le_max_left (s.indices 18) (innerEnd s)).trans
      (le_max_left (max (s.indices 18) (innerEnd s)) (outerEnd s))
  · change s.indices 16+2*s.indices 32042 ≤ frontier s
    simpa only [frontier,innerEnd,Nat.mul_comm] using (le_max_right (s.indices 18) (innerEnd s)).trans
      (le_max_left (max (s.indices 18) (innerEnd s)) (outerEnd s))
  · change s.indices 17+2*s.indices 32043 ≤ frontier s
    simpa only [frontier,outerEnd,Nat.mul_comm] using le_max_right (max (s.indices 18) (innerEnd s)) (outerEnd s)
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    simp [reserveState,Function.update_apply,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,
      hi.2.2.2.2.1,hi.2.2.2.2.2.1,hi.2.2.2.2.2.2]

end NLABalancedRecoveryReserve
end
