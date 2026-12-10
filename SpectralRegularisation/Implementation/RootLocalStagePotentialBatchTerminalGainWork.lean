module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialGainBridgeWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialSelectionMathWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialOuterCapsWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsMathCertificateWork

@[expose] public section

/-! Exact approved source gain statements, derived from actual mathematical
postconditions and accepted collision/sign proofs. No gain is an input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLocalStagePotential
open DeterministicSpectralRegularisation Matrix WithLp NLADegreeOneStationaryCount
open scoped BigOperators Matrix.Norms.L2Operator

theorem batch_gain (p : Parameters) (hAccelerated : accelerated p)
    (D : SimpleMatrixPencil p.n) (E F0 : CMatrix p.n) (successful : Finset (Fin p.n))
    (A : ℕ) (c0 z : ℂ)
    (hLeft : ‖(toLp 2 D.u : EuclideanSpace ℂ (Fin p.n))‖ ≤ 1)
    (hRight : ‖(toLp 2 D.v : EuclideanSpace ℂ (Fin p.n))‖ ≤ 1)
    (hNominal : frobeniusSquared F0 ≤ 1)
    (hMass : (paperM p.n p.depth:ℝ)/25 ≤ (successful.card:ℝ))
    (hMarked : ∀ i∈successful,4*NLASpectralBounds.nearestGap D.eigenvals i <
      (p.radius/16)*‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖)
    (phase : PhaseChoice p ⟨D.B,E⟩ (outerProduct D.u D.v) F0 A c0 z) :
    potential p (phasePoint p ⟨D.B,E⟩ (outerProduct D.u D.v) F0 z) ≥
      potential p ⟨D.B,E⟩+(paperM p.n p.depth:ℝ)/25 := by
  have hFull := phase_gain_from_mean p D E F0 A c0 z phase hNominal
  have hMean := batch_circle_mean p D successful hMass hMarked
  have hmNat := paperM_accelerated_lower p hAccelerated
  have hm : (32768:ℝ)≤(paperM p.n p.depth:ℝ) := by exact_mod_cast hmNat
  have hLogM := mul_le_mul_of_nonneg_right log_two_lower (Nat.cast_nonneg (paperM p.n p.depth): (0:ℝ)≤paperM p.n p.depth)
  nlinarith [hFull.2,log_retention_lower]


theorem terminal_gain (p : Parameters) (hTerminal : ¬accelerated p)
    (D : SimpleMatrixPencil p.n) (E : CMatrix p.n) (i : Fin p.n)
    (A : ℕ) (c0 z : ℂ) (C : CMatrix p.n)
    (hLeft : ‖(toLp 2 D.u : EuclideanSpace ℂ (Fin p.n))‖ ≤ 1)
    (hRight : ‖(toLp 2 D.v : EuclideanSpace ℂ (Fin p.n))‖ ≤ 1)
    (hMarked : 4*NLASpectralBounds.nearestGap D.eigenvals i <
      (p.radius/16)*‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖)
    (phase : PhaseChoice p ⟨D.B,E⟩ (outerProduct D.u D.v) (outerProduct D.u D.v) A c0 z)
    (hCorrection : frob C ≤ eta p)
    (hRetention : (9/10:ℝ)*‖(phasePoint p ⟨D.B,E⟩ (outerProduct D.u D.v)
      (outerProduct D.u D.v) z).B.charpoly.discr‖ ≤
      ‖(corrected (phasePoint p ⟨D.B,E⟩ (outerProduct D.u D.v)
        (outerProduct D.u D.v) z) C).B.charpoly.discr‖) :
    potential p (phasePoint p ⟨D.B,E⟩ (outerProduct D.u D.v) (outerProduct D.u D.v) z) ≥
      potential p ⟨D.B,E⟩+1 ∧
    potential p (corrected (phasePoint p ⟨D.B,E⟩ (outerProduct D.u D.v)
      (outerProduct D.u D.v) z) C) ≥ potential p ⟨D.B,E⟩+1 := by
  have hNominal := outer_frobenius_cap D.u D.v hLeft hRight
  have hFull := phase_gain_from_mean p D E (outerProduct D.u D.v) A c0 z phase hNominal
  have hMean := terminal_circle_mean p D i hMarked
  have hCorrect := correction_loss p (phasePoint p ⟨D.B,E⟩ (outerProduct D.u D.v)
    (outerProduct D.u D.v) z) C hFull.1 hRetention
  rw [paperM_nonaccelerated p hTerminal] at hFull
  norm_num only [Nat.cast_one] at hFull
  constructor
  · nlinarith [hFull.2,log_two_lower,log_retention_lower]
  · nlinarith [hFull.2,log_two_lower,log_retention_lower]

end NLARootLocalStagePotential
end
