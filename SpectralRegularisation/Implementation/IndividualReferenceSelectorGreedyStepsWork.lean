module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorGreedyCodeWork

@[expose] public section

/-! Literal descending-loop steps. Each level costs at most ten ordinary
instructions including its guard and return jump. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorGreedySteps
open DeterministicSpectralRegularisation NLAIndividualReferenceSelectorGreedyCode

def loaded (s : MachineState) : MachineState :=
  {s with
    pc:=17
    indices:=Function.update (Function.update (Function.update s.indices
      114201 (s.indices 114201-1)) 114204 (s.indices 114180+(s.indices 114201-1)))
      114202 (2*s.indices 114202)
    registers:=Function.update (Function.update s.registers 20 (trialValue s)) 22 (candidateValue s)}

theorem load_execute (s : MachineState) (hp : s.pc=11)
    (hOne : s.indices 114210=1) (hTwo : s.indices 114211=2)
    (hZero : s.indices 114212=0) (hLevel : 0<s.indices 114201) :
    execute greedyProgram 6 s=some (loaded s) := by
  simp [execute,step,greedyProgram,hp,hOne,hTwo,hZero,hLevel,loaded,trialValue,candidateValue,Nat.mul_comm]

theorem decision_execute (s : MachineState) (hOne : s.indices 114210=1) :
    ∃ ticks,ticks ≤ 4 ∧ execute greedyProgram ticks (loaded s)=some (descended s) := by
  by_cases h : candidateValue s ≤ s.registers 18
  · refine ⟨4,by decide,?_⟩
    simp [execute,step,greedyProgram,loaded,descended,nextGamma,nextPower,h,
      not_lt_of_ge h,hOne,Nat.add_comm]
  · refine ⟨2,by decide,?_⟩
    simp [execute,step,greedyProgram,loaded,descended,nextGamma,nextPower,h,
      lt_of_not_ge h]
    funext i
    by_cases h0 : i=0
    · subst i
      simp
    · by_cases h19 : i=19
      · subst i
        simp
      · simp [h0,h19]

theorem loop_execute (s : MachineState) (hp : s.pc=11)
    (hOne : s.indices 114210=1) (hTwo : s.indices 114211=2)
    (hZero : s.indices 114212=0) (hLevel : 0<s.indices 114201) :
    ∃ ticks,ticks ≤ 10 ∧ execute greedyProgram ticks s=some (descended s) := by
  obtain ⟨t,ht,he⟩:=decision_execute s hOne
  refine ⟨6+t,by omega,?_⟩
  rw [execute_add,load_execute s hp hOne hTwo hZero hLevel,Option.bind_some]
  exact he

theorem stop_execute (s : MachineState) (hp : s.pc=11)
    (hZero : s.indices 114212=0) (hLevel : s.indices 114201=0) :
    execute greedyProgram 1 s=some {s with pc:=21} := by
  simp [execute,step,greedyProgram,hp,hZero,hLevel]

theorem activation_execute (s : MachineState) :
    execute greedyProgram 1 (prepared s)=some
      {prepared s with pc:=if s.registers 17<ratioValue s then 11 else 21} := by
  simp [execute,step,greedyProgram,prepared]

end NLAIndividualReferenceSelectorGreedySteps
end
