module

public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdatePersistentWork

@[expose] public section

/-! Actual ABI equations for the four short ordinary-index setters. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualComplexRankOneUpdateABI
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLAIndividualComplexRankOneUpdateCode

theorem outer_values (s : MachineState) (hz : s.indices 111900=0) :
    (run outerSetup s).indices 91094=s.indices 111002 ∧
      (run outerSetup s).indices 91095=s.indices 111003 ∧
      (run outerSetup s).indices 0=s.indices 0 ∧
      (run outerSetup s).indices 31=s.indices 31 := by
  simp [run,outerSetup,applyAssignment,destination,value,hz]

theorem fill_values (s : MachineState) (hz : s.indices 111900=0) :
    (run fillSetup s).indices 0=s.indices 111006 ∧
      (run fillSetup s).indices 16=s.indices 111011 := by
  simp [run,fillSetup,applyAssignment,destination,value,hz]

theorem product_values (s : MachineState) (hz : s.indices 111900=0) :
    (run productSetup s).indices 0=s.indices 111006 ∧
      (run productSetup s).indices 15=s.indices 111010 ∧
      (run productSetup s).indices 16=s.indices 111011 ∧
      (run productSetup s).indices 17=s.indices 111012 := by
  simp [run,productSetup,applyAssignment,destination,value,hz]

theorem difference_values (s : MachineState) (hz : s.indices 111900=0) :
    (run differenceSetup s).indices 0=s.indices 111006 ∧
      (run differenceSetup s).indices 15=s.indices 111001 ∧
      (run differenceSetup s).indices 16=s.indices 111012 ∧
      (run differenceSetup s).indices 17=s.indices 111013 := by
  simp [run,differenceSetup,applyAssignment,destination,value,hz]

theorem setter_private_frame (assignments : List Assignment)
    (hLow : assignments.all (fun a=>decide (destination a < 111000))=true)
    (s : MachineState) (i : ℕ) (hi : 111000 ≤ i) :
    (run assignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha he
  have hb:=of_decide_eq_true ((List.all_eq_true.mp hLow) a ha)
  omega

theorem setters_private (s : MachineState) (i : ℕ) (hi : 111000 ≤ i) :
    (run outerSetup s).indices i=s.indices i ∧ (run fillSetup s).indices i=s.indices i ∧
      (run productSetup s).indices i=s.indices i ∧ (run differenceSetup s).indices i=s.indices i :=
  ⟨setter_private_frame _ (by decide +kernel) s i hi,
    setter_private_frame _ (by decide +kernel) s i hi,
    setter_private_frame _ (by decide +kernel) s i hi,
    setter_private_frame _ (by decide +kernel) s i hi⟩

end NLAIndividualComplexRankOneUpdateABI
end
