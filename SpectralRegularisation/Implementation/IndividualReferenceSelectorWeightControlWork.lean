module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorDefinitionsWork

@[expose] public section

/-! Actual weight accumulator initialization and priority decision. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorWeightControl
open DeterministicSpectralRegularisation

def headerProgram : Program := [
  .indexLiteral 114200 0 1,.indexLiteral 114014 0 2,.indexLiteral 114015 0 3,
  .indexLiteral 114220 0 4,.indexLiteral 114230 1 5,.indexLiteral 114231 0 6,.halt]

def initialized (s : MachineState) : MachineState :=
  {s with pc:=6,indices:=Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update s.indices 114200 0) 114014 0) 114015 0) 114220 0)
    114230 1) 114231 0}

def decisionProgram : Program := [
  .indexBranchLT 114004 114013 2 1,.indexLiteral 114016 0 5,
  .indexBranchLT 114014 0 4 3,.indexLiteral 114016 1 5,
  .indexLiteral 114016 2 5,.halt]

def decisionValue (s : MachineState) : ℕ :=
  if s.indices 114013 ≤ s.indices 114004 then 0 else if s.indices 0 ≤ s.indices 114014 then 1 else 2

def decided (s : MachineState) : MachineState :=
  {s with pc:=5,indices:=Function.update s.indices 114016 (decisionValue s)}

theorem header_correct (s : MachineState) (hp : s.pc=0) :
    execute headerProgram 6 s=some (initialized s) ∧ Halted headerProgram (initialized s) := by
  simp [execute,step,headerProgram,hp,initialized,Halted]

theorem header_values (s : MachineState) :
    (initialized s).indices 114200=0 ∧ (initialized s).indices 114014=0 ∧
    (initialized s).indices 114015=0 ∧ (initialized s).indices 114220=0 ∧
    (initialized s).indices 114230=1 ∧ (initialized s).indices 114231=0 := by
  simp [initialized]

theorem header_indices (s : MachineState) (i : ℕ)
    (h1 : i≠114200) (h2 : i≠114014) (h3 : i≠114015)
    (h4 : i≠114220) (h5 : i≠114230) (h6 : i≠114231) :
    (initialized s).indices i=s.indices i := by simp [initialized,h1,h2,h3,h4,h5,h6]

theorem decision_correct (s : MachineState) (hp : s.pc=0) :
    ∃ ticks,ticks ≤ 3 ∧ execute decisionProgram ticks s=some (decided s) ∧ Halted decisionProgram (decided s) := by
  by_cases hReturn : s.indices 114013 ≤ s.indices 114004
  · refine ⟨2,by omega,?_,?_⟩
    · simp [execute,step,decisionProgram,hp,decided,decisionValue,hReturn,not_lt_of_ge hReturn]
    · simp [Halted,decisionProgram,decided]
  · have hBad : s.indices 114004<s.indices 114013:=by omega
    by_cases hIndividual : s.indices 0 ≤ s.indices 114014
    · refine ⟨3,by omega,?_,?_⟩
      · simp [execute,step,decisionProgram,hp,decided,decisionValue,hReturn,hBad,hIndividual,
          not_lt_of_ge hIndividual]
      · simp [Halted,decisionProgram,decided]
    · have hBatch : s.indices 114014<s.indices 0:=by omega
      refine ⟨3,by omega,?_,?_⟩
      · simp [execute,step,decisionProgram,hp,decided,decisionValue,hReturn,hBad,hIndividual,hBatch]
      · simp [Halted,decisionProgram,decided]

theorem decision_indices (s : MachineState) (i : ℕ) (hi : i≠114016) :
    (decided s).indices i=s.indices i := by simp [decided,hi]

end NLAIndividualReferenceSelectorWeightControl
end
