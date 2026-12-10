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

theorem individual_gain (p : Parameters) (hAccelerated : accelerated p)
    (D : SimpleMatrixPencil p.n) (E : CMatrix p.n) (gamma : Fin p.n → ℕ)
    (u0 v0 : Fin p.n → ℂ) (k A : ℕ) (c0 z : ℂ) (C : CMatrix p.n)
    (directions : NLAIndividualAllocatedDirectionsMath.Certificate p.n D.X D.W
      (fun i=>(gamma i:ℝ)) u0 v0 D.u (fun i=>star (D.v i)) k)
    (hWeight : p.n ≤ ∑ i,gamma i)
    (hWindow : ∀ i,0 < gamma i → (2:ℝ)^(gamma i) ≤
      p.radius*‖basisProjector D.X D.W i‖/
        ((2:ℝ)^16*(p.n:ℝ)*NLASpectralBounds.nearestGap D.eigenvals i))
    (phase : PhaseChoice p ⟨D.B,E⟩ (outerProduct D.u D.v) (outerProduct D.u D.v) A c0 z)
    (hCorrection : frob C ≤ eta p)
    (hRetention : (9/10:ℝ)*‖(phasePoint p ⟨D.B,E⟩ (outerProduct D.u D.v)
      (outerProduct D.u D.v) z).B.charpoly.discr‖ ≤
      ‖(corrected (phasePoint p ⟨D.B,E⟩ (outerProduct D.u D.v)
        (outerProduct D.u D.v) z) C).B.charpoly.discr‖) :
    potential p (phasePoint p ⟨D.B,E⟩ (outerProduct D.u D.v) (outerProduct D.u D.v) z) ≥
      potential p ⟨D.B,E⟩+(∑ i,(gamma i:ℝ))/100 ∧
    potential p (corrected (phasePoint p ⟨D.B,E⟩ (outerProduct D.u D.v)
      (outerProduct D.u D.v) z) C) ≥ potential p ⟨D.B,E⟩+(∑ i,(gamma i:ℝ))/100 := by
  have hu := directions.norm_left
  have hv := directions.norm_right
  change ‖(toLp 2 D.u : EuclideanSpace ℂ (Fin p.n))‖≤1 at hu
  change ‖(toLp 2 (fun i=>star (D.v i)) : EuclideanSpace ℂ (Fin p.n))‖≤1 at hv
  rw [euclidean_star_norm] at hv
  have hNominal := outer_frobenius_cap D.u D.v hu hv
  have hFull := phase_gain_from_mean p D E (outerProduct D.u D.v) A c0 z phase hNominal
  have hMass : (∑ i,(gamma i:ℝ))/25≤∑ i,if ‖basisProjector D.X D.W i‖/(64*(p.n:ℝ))≤
      ‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖ then (gamma i:ℝ) else 0 := by
    have hm := directions.mass
    convert hm using 1
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only [NLAIndividualCoordinateAdjustment.rowOverlap,projectorOverlap]
    split_ifs <;> first | rfl | contradiction
  have hMean := individual_circle_mean p D gamma hMass hWindow
  have hCorrect := correction_loss p (phasePoint p ⟨D.B,E⟩ (outerProduct D.u D.v)
    (outerProduct D.u D.v) z) C hFull.1 hRetention
  let W : ℝ := ∑ i,(gamma i:ℝ)
  have hWN : (p.n:ℝ)≤W := by dsimp [W];exact_mod_cast hWeight
  have hLarge : (1048576:ℝ)≤W := by
    have hnNat : 1048576≤p.n := by simpa using hAccelerated.2
    have hnReal : (1048576:ℝ)≤p.n := by exact_mod_cast hnNat
    linarith
  have hM : (paperM p.n p.depth:ℝ)≤W := by
    have hm : (paperM p.n p.depth:ℝ)≤p.n := by exact_mod_cast (paperM_bounds p).2
    linarith
  have hLogW := mul_le_mul_of_nonneg_right log_two_lower (by linarith : (0:ℝ)≤W)
  change (W/50)*Real.log 2≤_ at hMean
  constructor
  · nlinarith [hFull.2,log_retention_lower]
  · nlinarith [hFull.2,log_retention_lower]

end NLARootLocalStagePotential
end
