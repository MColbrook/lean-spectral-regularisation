module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorDefinitionsWork

@[expose] public section

/-! Actual natural sum and strict-maximum/least-index update. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorWeightPost
open DeterministicSpectralRegularisation

def postProgram : Program := [
  .indexAdd 114014 114014 114202 1,.indexBranchLT 114220 114202 2 4,
  .indexAdd 114220 114202 114231 3,.indexAdd 114015 114200 114231 4,
  .indexAdd 114200 114200 114230 5,.halt]

def counted (s : MachineState) : MachineState :=
  {s with pc:=1,indices:=Function.update s.indices 114014 (s.indices 114014+s.indices 114202)}

def maxed (s : MachineState) : MachineState :=
  if s.indices 114220<s.indices 114202 then
    {counted s with pc:=4,indices:=Function.update (Function.update (counted s).indices
      114220 (s.indices 114202)) 114015 (s.indices 114200)}
  else {counted s with pc:=4}

def finished (s : MachineState) : MachineState :=
  {maxed s with pc:=5,indices:=Function.update (maxed s).indices 114200 (s.indices 114200+1)}

theorem program_length : postProgram.length=6 := by decide

theorem count_execute (s : MachineState) (hp : s.pc=0) :
    execute postProgram 1 s=some (counted s) := by
  simp [execute,step,postProgram,hp,counted]

theorem max_execute (s : MachineState) (hz : s.indices 114231=0) :
    ∃ ticks,ticks ≤ 3 ∧ execute postProgram ticks (counted s)=some (maxed s) := by
  by_cases h : s.indices 114220<s.indices 114202
  · refine ⟨3,by decide,?_⟩
    simp [execute,step,postProgram,counted,maxed,h,hz]
  · refine ⟨1,by decide,?_⟩
    simp [execute,step,postProgram,counted,maxed,h]

theorem advance_execute (s : MachineState) (ho : s.indices 114230=1) :
    execute postProgram 1 (maxed s)=some (finished s) := by
  by_cases h : s.indices 114220<s.indices 114202 <;>
    simp [execute,step,postProgram,maxed,counted,finished,h,ho]

theorem program_correct (s : MachineState) (hp : s.pc=0)
    (ho : s.indices 114230=1) (hz : s.indices 114231=0) :
    ∃ ticks,ticks ≤ 5 ∧ execute postProgram ticks s=some (finished s) ∧ Halted postProgram (finished s) := by
  obtain ⟨t,ht,he⟩:=max_execute s hz
  refine ⟨1+(t+1),by omega,?_,?_⟩
  · rw [execute_add,count_execute s hp,Option.bind_some,execute_add,he,Option.bind_some]
    exact advance_execute s ho
  · simp [Halted,postProgram,finished]

theorem finished_values (s : MachineState) :
    (finished s).indices 114014=s.indices 114014+s.indices 114202 ∧
    (finished s).indices 114015=(if s.indices 114220<s.indices 114202 then s.indices 114200 else s.indices 114015) ∧
    (finished s).indices 114220=max (s.indices 114220) (s.indices 114202) ∧
    (finished s).indices 114200=s.indices 114200+1 := by
  by_cases h : s.indices 114220<s.indices 114202
  · simp [finished,maxed,counted,h,max_eq_right h.le]
  · simp [finished,maxed,counted,h,max_eq_left (le_of_not_gt h)]

theorem finished_memory (s : MachineState) : (finished s).memory=s.memory := by
  by_cases h : s.indices 114220<s.indices 114202 <;> simp [finished,maxed,counted,h]

theorem finished_reals (s : MachineState) : (finished s).registers=s.registers := by
  by_cases h : s.indices 114220<s.indices 114202 <;> simp [finished,maxed,counted,h]

theorem finished_indices (s : MachineState) (i : ℕ)
    (h1 : i≠114014) (h2 : i≠114015) (h3 : i≠114220) (h4 : i≠114200) :
    (finished s).indices i=s.indices i := by
  by_cases h : s.indices 114220<s.indices 114202 <;> simp [finished,maxed,counted,h,h1,h2,h3,h4]

end NLAIndividualReferenceSelectorWeightPost
end
