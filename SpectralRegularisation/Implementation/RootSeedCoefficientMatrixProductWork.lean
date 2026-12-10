module

public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientMatrixMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedKrylovMachine

theorem product_phase (q R : ℕ) (initial u : MachineState) (hL : Layout q R initial)
    (h : LocalData q R initial u (productBase q R initial))
    (hKUnit : IsUnit (NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0)
      (initial.indices 19) initial.memory)) :
    ∃ f, execute NLAOrdinaryRectangularProductProgram.matrixProgram
      (NLAOrdinaryRectangularProductProgram.clock (initial.indices 0) (initial.indices 0))
      {run productAssignments {u with pc:=0} with pc:=0}=some f ∧
      Halted NLAOrdinaryRectangularProductProgram.matrixProgram f ∧ ProductData q R initial f := by
  let b := run productAssignments {u with pc:=0}
  have hv := product_values (h.allocated.pc_transfer 0)
  have hbMem : b.memory=u.memory := run_memory productAssignments {u with pc:=0}
  obtain ⟨f,he,hh,hProd,hm,hForeign⟩ :=
    NLARootSeedConjugationMachine.square_product_kernel (initial.indices 0)
      (initial.indices 19) (upperBase q R initial) (productBase q R initial)
      hL.product_inputs_before.1 hL.product_inputs_before.2 {b with pc:=0}
      rfl hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2
  have hfLower : ∀ addr, addr < productBase q R initial → f.memory addr=u.memory addr := by
    intro addr ha
    exact (hm addr (Or.inl ha)).trans (congrFun hbMem addr)
  have hT : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (upperBase q R initial)
      f.memory=NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (upperBase q R initial)
        u.memory :=
    NLARootSeedInverseMachine.matrix_below _ _ _ u f
      (upper_before_product q R initial).le hfLower
  have hK : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (initial.indices 19)
      u.memory=NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (initial.indices 19)
        initial.memory :=
    NLARootSeedInverseMachine.matrix_below _ _ _ initial u hL.krylov_end
      (fun addr ha => h.outside addr (Or.inl ha))
  have hProduct : NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (productBase q R initial)
      f.memory=NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0) (initial.indices 19)
        initial.memory*NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0)
          (upperBase q R initial) f.memory := by
    simpa only [hbMem,hK,hT] using hProd
  have hTUnit : IsUnit (NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0)
      (upperBase q R initial) f.memory) := by
    rw [hT]
    exact h.upper_unit
  have hFUnit : IsUnit (NLARootSeedKrylovWordBridge.matrixWords (initial.indices 0)
      (productBase q R initial) f.memory) := by
    rw [hProduct]
    exact hKUnit.mul hTUnit
  refine ⟨f,he,hh,?_⟩
  constructor
  · constructor
    · apply (setters_allocated (h.allocated.pc_transfer 0) productAssignments (by simp)).preserved
      intro i hi hj
      exact hForeign.indices i (by omega)
    · exact upper_values_transfer q R initial u f hT h.upper_values
    · exact hTUnit
    · intro addr ha
      have hSpan : addr < productBase q R initial ∨
          productBase q R initial+2*(initial.indices 0*initial.indices 0) ≤ addr := by
        dsimp [inverseBase,productBase,upperBase] at ha ⊢
        omega
      have hPrior : addr < reverseBase q R initial ∨ productBase q R initial ≤ addr := by
        dsimp [inverseBase] at ha
        omega
      exact ((hm addr hSpan).trans (congrFun hbMem addr)).trans (h.outside addr hPrior)
    · constructor
      · intro i hi
        exact (hForeign.indices i (by omega)).trans
          ((setters_high q R productAssignments (by simp) {u with pc:=0} i hi).trans
            (h.foreign.indices i hi))
      · intro i hi
        exact (hForeign.reals i hi).trans
          ((congrFun (run_reals productAssignments {u with pc:=0}) i).trans (h.foreign.reals i hi))
  · exact hProduct
  · exact hFUnit

end NLARootSeedCoefficientMatrixMachine
end
