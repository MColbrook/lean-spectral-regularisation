module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorGreedyCodeWork

@[expose] public section

/-! Exact published exponent and complete frames for one weight word. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorGreedyResult
open DeterministicSpectralRegularisation NLAIndividualReferenceSelectorGreedyCode

structure Result (initial : MachineState) (g : ℕ) (final : MachineState) : Prop where
  gamma : final.indices 114202=g
  word : final.memory (weightAddress initial)=(g:ℝ)
  memory : ∀ a,a≠weightAddress initial → final.memory a=initial.memory a
  metadata : ∀ i,ProtectedIndex i → final.indices i=initial.indices i
  reals : ∀ i,ProtectedReal i → final.registers i=initial.registers i

theorem publish_result {initial s : MachineState} {j g : ℕ} {p : ℝ}
    (h : Cache initial j g p s) : Result initial g (published s) := by
  have hBase:=h.metadata 114012 (by unfold ProtectedIndex;decide)
  have hIndex:=h.metadata 114200 (by unfold ProtectedIndex;decide)
  have hAddress : weightAddress s=weightAddress initial := by
    simp only [weightAddress,hBase,hIndex]
  constructor
  · simpa [published] using h.gamma
  · simp only [published,hAddress,Function.update_self,h.gamma]
  · intro a ha
    simpa only [published,hAddress,Function.update_of_ne ha] using congrFun h.memory a
  · intro i hi
    have h208 : i≠114208:=hi.2.2.2.2.1
    simpa only [published,Function.update_of_ne h208] using h.metadata i hi
  · intro i hi
    have h23 : i≠23:=hi.2.2.2.2
    simpa only [published,Function.update_of_ne h23] using h.reals i hi

theorem result_pc_transfer {initial final : MachineState} {g : ℕ}
    (h : Result initial g final) (pc : ℕ) : Result initial g {final with pc:=pc} := by exact {h with}

end NLAIndividualReferenceSelectorGreedyResult
end
