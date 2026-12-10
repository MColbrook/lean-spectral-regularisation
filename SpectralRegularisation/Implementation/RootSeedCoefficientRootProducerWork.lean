module

public import SpectralRegularisation.Implementation.RootSeedCoefficientDataWork
public import SpectralRegularisation.Implementation.RootSeedNormalizedRootExecutionWork

@[expose] public section

/-! Consume the actual decoded characteristic-coefficient data, rather than
supplying a polynomial or a future root table. The root producer retains the
persistent coefficient/Krylov/inverse data by its proved prefix frame.
The clipped-matrix norm and computed precision equality remain explicit. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientRootProducer
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootSeedKrylovWordBridge NLARootSeedRowUpdateMachine
  NLARootSeedNormalizedRootProgram NLARootSeedNormalizedRootExecution
open scoped Matrix.Norms.L2Operator

theorem coefficient_data_preserved {initial final : MachineState} {bits : ℕ} {p : ℂ[X]}
    (hData : CoefficientData initial) (h : Result (initial.indices 0) bits p initial final) :
    CoefficientData final := by
  apply hData.prefix_transfer h.dimension
    (h.metadata 16 (by decide) (by decide)) (h.metadata 26 (by decide) (by decide))
    (h.metadata 29 (by decide) (by decide)) (h.metadata 30 (by decide) (by decide))
    ?_ h.memory_prefix
  rw [h.frontier,h.output]
  unfold NLARootCirclePreparationProgram.workspaceEnd
  omega

theorem coefficientRootProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hData : CoefficientData initial)
    (hNorm : ‖matrixWords (initial.indices 0) (initial.indices 16) initial.memory‖ ≤ 2)
    (hBits : initial.indices 4500=
      NLARootSeedActualRootBounds.seedBits (initial.indices 0) (initial.indices 91010)) :
    ∃ ticks final,execute seedRootProgram ticks initial=some final ∧ Halted seedRootProgram final ∧
      final.pc=size ∧ CoefficientData final ∧
      Result (initial.indices 0)
        (NLARootSeedActualRootBounds.seedBits (initial.indices 0) (initial.indices 91010))
        (matrixWords (initial.indices 0) (initial.indices 16) initial.memory).charpoly initial final ∧
      (ticks:ℝ) ≤ (NLARootCirclePreparationExecution.preparationClock 2 (initial.indices 0):ℝ)+
        NLARootRecursionLogBudget.rootCoefficient*NLARootRecursionPositiveMass.weight (initial.indices 0)*
          (NLARootRecursionLogSize.inputLog (initial.indices 0)
            (NLARootSeedActualRootBounds.seedBits (initial.indices 0) (initial.indices 91010))
            (NLARootCirclePreparationProgram.workspaceEnd 2 (initial.indices 0) (initial.indices 31)):ℝ)^12+
        11*(initial.indices 0:ℝ)+77 := by
  have hn : 0 < initial.indices 0 := by have h := hData.dimension; omega
  obtain ⟨ticks,final,he,hh,hpc,hResult,ht⟩ := seedRootProgram_correct (initial.indices 0)
    (NLARootSeedActualRootBounds.seedBits (initial.indices 0) (initial.indices 91010)) hn
    (NLARootSeedActualRootBounds.seedBits_ge _ _ hn)
    (matrixWords (initial.indices 0) (initial.indices 16) initial.memory).charpoly
    (Matrix.charpoly_monic _) (by simp only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin])
    (by intro z hz; exact (NLASpectralBounds.charpoly_root_norm_le_matrix_norm _ z hz).trans hNorm)
    initial hp rfl hBits hData.polynomial_end
    (by intro j hj; exact hData.meaning.1 j (by omega))
  exact ⟨ticks,final,he,hh,hpc,coefficient_data_preserved hData hResult,hResult,ht⟩

end NLARootSeedCoefficientRootProducer
end
