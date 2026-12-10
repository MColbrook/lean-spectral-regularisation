module

public import SpectralRegularisation.Implementation.GeneralRectangularProductWordsWork
public import SpectralRegularisation.Implementation.RootBatchDerivativeCofactorPairingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Pairing
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLAResolventVectorAccuracy
  NLAResolventVectorAlgebra NLAResolventVectorDerivatives NLARootGeneralCandidate
  NLAGeneralRectangularProductWords NLAPolynomialDegree
open scoped Matrix.Norms.L2Operator
/-- The two ordinary, nonconjugating rectangular products with a scalar negation produce the source pairing. -/
theorem contracted_value {n r s:ℕ} (D:SourceData n r s) (z:ℂ) (rc:Fin r) (lc:Fin s)
    (mem mid:ℕ→ℝ) (L J R tmp:ℕ)
    (hL:∀ α:Fin s,NLAPolynomialDegree.readComplex mem L α.val=(leftSmall D.eigenvals z D.Q D.F D.S).adjugate lc α)
    (hJ:∀ (α:Fin s) (β:Fin r),NLAPolynomialDegree.readComplex mem J (α.val*r+β.val)=interactionDerivative D.eigenvals z D.Q D.S α β)
    (hR:∀ β:Fin r,NLAPolynomialDegree.readComplex mid R β.val=(rightSmall D.eigenvals z D.Q D.F D.S).adjugate β rc)
    (first:∀ β:Fin r,NLAPolynomialDegree.readComplex mid tmp β.val=entryValue mem r s L J 0 β.val):
    -entryValue mid 1 r tmp R 0 0=sourcePairing D z rc lc:=by
  rw [sourcePairing_eq_resolvent_formula]
  congr 1
  unfold entryValue
  rw [←Fin.sum_univ_eq_sum_range]
  simp only [Nat.zero_mul,Nat.zero_add,Nat.mul_one,Nat.add_zero]
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro β hb
  rw [first β,hR β]
  congr 1
  unfold entryValue
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro α ha
  simp only [Nat.zero_mul,Nat.zero_add,hL,hJ]
  rfl
end NLARootBatch.Pairing
end
