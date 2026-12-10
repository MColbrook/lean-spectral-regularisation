module

public import SpectralRegularisation.Implementation.RootSeedAllocatedExecutionWork
public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixLayoutWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientMatrixMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem basis_krylov_isUnit {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedBasisMachine.Output q R s f pairs) :
    IsUnit (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 19) f.memory) := by
  have hd := congrArg Matrix.det h.inverse_left
  rw [Matrix.det_mul, h.basis, Matrix.det_mul, Matrix.det_one] at hd
  have hk : (NLARootSeedKrylov.krylovMatrix
      (NLARootSeedInitializedMachine.reducedH s pairs)).det ≠ 0 := by
    intro hz
    simp only [hz, mul_zero] at hd
    exact zero_ne_one hd
  rw [h.krylov]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hk)

theorem characteristic_pointer_values {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedCharacteristicMachine.Output q R s f pairs) :
    f.indices 0=s.indices 0 ∧ f.indices 19=s.indices 19 ∧
      f.indices 20=s.indices 20 ∧ f.indices 24=s.indices 24 := by
  exact ⟨h.seed.count.trans (NLARootSeedCharacteristicMachine.capture_low s 0 (by decide)),
    h.seed.kbase.trans (NLARootSeedCharacteristicMachine.capture_low s 19 (by decide)),
    h.seed.wbase.trans (NLARootSeedCharacteristicMachine.capture_low s 20 (by decide)),
    h.seed.cbase.trans (NLARootSeedCharacteristicMachine.capture_low s 24 (by decide))⟩

theorem characteristic_layout {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedCharacteristicMachine.Output q R s f pairs)
    (hq : 2 ≤ q) (hL : NLARootSeedBasisMachine.Layout s) : Layout q R f := by
  obtain ⟨h0,h19,h20,h24⟩ := characteristic_pointer_values h
  have hn : 2 ≤ f.indices 0 := by simpa only [h0] using hL.count
  constructor
  · exact hn
  · calc
      _=NLARootSeedCharacteristicMachine.tableBase s+2*(s.indices 0+1) := by
        rw [h.pbase,h0]
      _ ≤ NLAUniformGramInverseRoot.workspaceEnd q R (s.indices 0) (s.indices 20) (s.indices 24) :=
        NLARootSeedCharacteristicMachine.scratch_capacity q R s hL
      _=NLAUniformGramInverseRoot.workspaceEnd q R (f.indices 0) (f.indices 20) (f.indices 24) := by
        rw [h0,h20,h24]
      _ ≤ reverseBase q R f := old_workspace_before_reverse q R f hq hn
  · have hk := hL.matrix_before_c (s.indices 19) (by simp)
    rw [h19,h0]
    unfold reverseBase polynomialFrontier
    rw [h0,h20,h24]
    nlinarith

theorem characteristic_top_word {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedCharacteristicMachine.Output q R s f pairs) :
    NLAPolynomialDegree.readComplex f.memory (f.indices 26) (f.indices 0)=1 := by
  have h0 := (characteristic_pointer_values h).1
  rw [h0,h.coefficients (s.indices 0) le_rfl]
  exact NLARootSeedCharacteristicSolve.charpoly_top_coefficient _

theorem characteristic_krylov_isUnit {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedCharacteristicMachine.Output q R s f pairs) :
    IsUnit (NLARootSeedKrylovWordBridge.matrixWords (f.indices 0) (f.indices 19) f.memory) := by
  obtain ⟨h0,h19,h20,h24⟩ := characteristic_pointer_values h
  have hk := basis_krylov_isUnit h.seed
  change IsUnit (NLARootSeedKrylovWordBridge.matrixWords
    ((run NLARootSeedCharacteristicMachine.captureAssignments s).indices 0)
    ((run NLARootSeedCharacteristicMachine.captureAssignments s).indices 19) f.memory) at hk
  rw [NLARootSeedCharacteristicMachine.capture_low s 0 (by decide),
    NLARootSeedCharacteristicMachine.capture_low s 19 (by decide)] at hk
  have hdim : ∀ (m n : ℕ), m=n → ∀ (base : ℕ),
      IsUnit (NLARootSeedKrylovWordBridge.matrixWords n base f.memory) →
      IsUnit (NLARootSeedKrylovWordBridge.matrixWords m base f.memory) := by
    intro m n heq base hu
    subst n
    exact hu
  apply hdim _ _ h0
  simpa only [h19] using hk

theorem allocated_coefficient_inputs {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : NLARootSeedAllocatedMachine.Output q R s f pairs)
    (hq : 2 ≤ q) (hn : 2 ≤ s.indices 0) :
    Layout q R f ∧
      NLAPolynomialDegree.readComplex f.memory (f.indices 26) (f.indices 0)=1 ∧
      IsUnit (NLARootSeedKrylovWordBridge.matrixWords (f.indices 0) (f.indices 19) f.memory) := by
  exact ⟨characteristic_layout h.characteristic hq
      (NLARootSeedAllocatedMachine.allocator_layout s hn),
    characteristic_top_word h.characteristic,characteristic_krylov_isUnit h.characteristic⟩

end NLARootSeedCoefficientMatrixMachine
end
