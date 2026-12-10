module

public import SpectralRegularisation.Implementation.RootSeedCoefficientEndpointWork
public import SpectralRegularisation.Implementation.RootSeedCorrectionCoefficientNormWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine
open DeterministicSpectralRegularisation NLAPolynomialDegree NLARootSeedKrylovWordBridge
open NLARootSeedCoefficientMatrix NLARootResidualCover
open scoped Matrix.Norms.L2Operator

theorem Output.error_bound {initial final : MachineState} (h : Output initial final)
    (hData : CoefficientData initial) (target : Polynomial ℂ)
    (hF : ∀ j, j ≤ initial.indices 0 →
      readComplex initial.memory (initial.indices 91050) j=target.coeff j) :
    ‖matrixWords (initial.indices 0) (final.indices 34) final.memory-
        matrixWords (initial.indices 0) (initial.indices 16) initial.memory‖ ≤
      ‖(candidateCoefficientMatrix (matrixWords (initial.indices 0) (initial.indices 16) initial.memory))⁻¹‖*
        coefficientNorm ((matrixWords (initial.indices 0) (initial.indices 16) initial.memory).charpoly-target) := by
  have hpos : 0 < initial.indices 0 := by have hh := hData.dimension; omega
  rw [h.matrix_meaning _ target hpos rfl
    (fun j hj => hData.meaning.1 j (Nat.le_of_lt hj))
    (fun j hj => hF j (Nat.le_of_lt hj)) hData.meaning.2.2.2]
  exact NLARootSeedCorrectionCoefficientNorm.assigned_correction_l1_bound _ hpos target

theorem rowUpdateProgram_error_bound (initial : MachineState) (hp : initial.pc=0)
    (hData : CoefficientData initial) (target : Polynomial ℂ)
    (hF : ∀ j, j ≤ initial.indices 0 →
      readComplex initial.memory (initial.indices 91050) j=target.coeff j)
    (hMonic : target.Monic) (hDegree : target.natDegree=initial.indices 0) :
    ∃ ticks final, execute rowUpdateProgram ticks initial=some final ∧ Halted rowUpdateProgram final ∧
      ticks ≤ 500*(initial.indices 0+1)^2 ∧ Output initial final ∧ CoefficientData final ∧
      (matrixWords (initial.indices 0) (final.indices 34) final.memory).charpoly=target ∧
      ‖matrixWords (initial.indices 0) (final.indices 34) final.memory-
          matrixWords (initial.indices 0) (initial.indices 16) initial.memory‖ ≤
        ‖(candidateCoefficientMatrix (matrixWords (initial.indices 0) (initial.indices 16) initial.memory))⁻¹‖*
          coefficientNorm ((matrixWords (initial.indices 0) (initial.indices 16) initial.memory).charpoly-target) := by
  obtain ⟨ticks,final,he,hh,ht,ho,hd,hChar⟩ :=
    rowUpdateProgram_charpoly initial hp hData target hF hMonic hDegree
  exact ⟨ticks,final,he,hh,ht,ho,hd,hChar,ho.error_bound hData target hF⟩

end NLARootSeedRowUpdateMachine
end
