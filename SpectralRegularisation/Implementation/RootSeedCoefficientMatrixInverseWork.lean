module

public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientMatrixMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem inverse_phase (inverseProgram : Program) (q R : ℕ) (C : ℝ)
    (hSpec : NLAExternalUniformInverseBackend.StandaloneSpec inverseProgram q R 3 C)
    (hq : 2 ≤ q) (initial f : MachineState) (hL : Layout q R initial)
    (h : ProductData q R initial f) :
    ∃ ticks g, execute inverseProgram ticks {run inverseAssignments {f with pc:=0} with pc:=0}=some g ∧
      Halted inverseProgram g ∧
      (ticks:ℝ) ≤ C*((max 1 (initial.indices 0):ℕ):ℝ)^(3:ℕ) ∧
      InverseData q R initial g := by
  let b := run inverseAssignments {f with pc:=0}
  have hv := inverse_values (h.allocated.pc_transfer 0)
  have hbMem : b.memory=f.memory := run_memory inverseAssignments {f with pc:=0}
  have hUnit : IsUnit (NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0)
      (productBase q R initial) b.memory) := by
    rw [hbMem]
    exact h.product_unit
  obtain ⟨ticks,g,he,hh,ht,hLeft,hRight,hLower,hm,hi,hr⟩ :=
    NLARootSeedInverseMachine.inverse_kernel inverseProgram q R C hSpec (initial.indices 0)
      (productBase q R initial) (inverseBase q R initial) {b with pc:=0}
      rfl hv.1 hv.2.1 hv.2.2 (product_before_inverse q R initial).le hUnit
  have hBelow : ∀ addr, addr < inverseBase q R initial → g.memory addr=f.memory addr := by
    intro addr ha
    exact (hLower addr ha).trans (congrFun hbMem addr)
  have hTEnd : upperBase q R initial+2*(initial.indices 0*initial.indices 0) ≤
      inverseBase q R initial := by
    rw [upper_before_product]
    unfold inverseBase
    omega
  have hT : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (upperBase q R initial)
      g.memory=NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0)
        (upperBase q R initial) f.memory :=
    NLARootSeedInverseMachine.matrix_below _ _ _ f g hTEnd hBelow
  have hR : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (productBase q R initial)
      g.memory=NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0)
        (productBase q R initial) f.memory :=
    NLARootSeedInverseMachine.matrix_below _ _ _ f g (product_before_inverse q R initial).le hBelow
  have hRev : reverseBase q R initial ≤ inverseBase q R initial := by
    unfold inverseBase productBase upperBase
    omega
  have hOutputEnd := inverse_output_before_frontier q R initial
  have hScratchEnd := inverse_workspace_before_frontier q R initial hq hL.dimension
  have hFresh : inverseBase q R initial+2*(initial.indices 0*initial.indices 0) ≤
      NLAUniformGramInverseRootSetup.freshBase (initial.indices 0)
        (productBase q R initial) (inverseBase q R initial) := by
    simpa only [Nat.mul_assoc,NLAUniformGramInverseRootSetup.freshBase] using
      (Nat.le_max_right (productBase q R initial+2*initial.indices 0*initial.indices 0)
        (inverseBase q R initial+2*initial.indices 0*initial.indices 0))
  refine ⟨ticks,g,he,hh,ht,?_⟩
  constructor
  · constructor
    · apply (setters_allocated (h.allocated.pc_transfer 0) inverseAssignments (by simp)).preserved
      intro i hiBound hjBound
      exact hi i (by omega)
    · exact upper_values_transfer q R initial f g hT h.upper_values
    · rw [hT]
      exact h.upper_unit
    · intro addr ha
      have hOut : addr < inverseBase q R initial ∨
          inverseBase q R initial+2*(initial.indices 0*initial.indices 0) ≤ addr := by
        rcases ha with hLow | hHigh
        · exact Or.inl (hLow.trans_le hRev)
        · exact Or.inr (hOutputEnd.trans hHigh)
      have hSpace : addr < NLAUniformGramInverseRootSetup.freshBase (initial.indices 0)
          (productBase q R initial) (inverseBase q R initial) ∨
          NLAUniformGramInverseRoot.workspaceEnd q R (initial.indices 0)
            (productBase q R initial) (inverseBase q R initial) ≤ addr := by
        rcases ha with hLow | hHigh
        · left
          omega
        · exact Or.inr (hScratchEnd.trans hHigh)
      have hPrior : addr < reverseBase q R initial ∨ inverseBase q R initial ≤ addr := by
        rcases ha with hLow | hHigh
        · exact Or.inl hLow
        · right
          omega
      exact ((hm addr hOut hSpace).trans (congrFun hbMem addr)).trans (h.outside addr hPrior)
    · constructor
      · intro i hiBound
        exact (hi i (by omega)).trans
          ((setters_high q R inverseAssignments (by simp) {f with pc:=0} i hiBound).trans
            (h.foreign.indices i hiBound))
      · intro i hiBound
        exact (hr i (by omega)).trans
          ((congrFun (run_reals inverseAssignments {f with pc:=0}) i).trans
            (h.foreign.reals i hiBound))
  · rw [hR,hT]
    exact h.product
  · exact hLeft
  · exact hRight

end NLARootSeedCoefficientMatrixMachine
end
