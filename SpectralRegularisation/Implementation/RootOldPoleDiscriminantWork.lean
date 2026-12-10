module

public import SpectralRegularisation.Implementation.RootPolynomialDiskChangeWork
public import SpectralRegularisation.Implementation.RootOldPoleFrobeniusWork

@[expose] public section

/-! The paper's exact initial old-pole scale and discriminant retention.
All circle bounds are derived from actual matrix/vector norms. The scale
is a minimum of explicit field expressions; its ordinary implementation
and the full old-pole producer remain separate execution obligations. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleDiscriminant
open DeterministicSpectralRegularisation Matrix WithLp
  NLARootPolynomialDiskChange NLARootOldPoleFrobenius NLARootOldPoleDirections
open scoped BigOperators Matrix.Norms.L2Operator

def starterScale (n : ℕ) (h G0 : ℝ) : ℝ :=
  min (h/(n:ℝ)^10) (G0/(1024*(n:ℝ)^3*(8:ℝ)^(n*(n-1))))

theorem starter_scale_positive (n : ℕ) (hn : 1 ≤ n) (h G0 : ℝ)
    (hh : 0 < h) (hG : 0 < G0) : 0 < starterScale n h G0 := by
  have hN : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold starterScale
  exact lt_min (by positivity) (by positivity)

theorem starter_scale_le_radius (n : ℕ) (h G0 : ℝ) :
    starterScale n h G0 ≤ h/(n:ℝ)^10 := min_le_left _ _

theorem starter_scale_le_discriminant (n : ℕ) (h G0 : ℝ) :
    starterScale n h G0 ≤ G0/(1024*(n:ℝ)^3*(8:ℝ)^(n*(n-1))) := min_le_right _ _

theorem starter_scale_lt_one (n : ℕ) (hn : 1 ≤ n) (h G0 : ℝ)
    (hh : 0 < h) (hu : h < 1) : starterScale n h G0 < 1 := by
  have hN : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hPow : (1:ℝ) ≤ (n:ℝ)^10 := one_le_pow₀ hN
  have hDiv : h/(n:ℝ)^10 ≤ h := (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hPow)).mpr (by
    nlinarith only [hPow,hh])
  exact (starter_scale_le_radius n h G0).trans_lt (hDiv.trans_lt hu)

theorem outer_norm_le_one {n : ℕ} (u v : Fin n → ℂ)
    (hu : ‖(toLp 2 u : EuclideanSpace ℂ (Fin n))‖ ≤ 1)
    (hv : ‖(toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ≤ 1) : ‖outerProduct u v‖ ≤ 1 := by
  rw [outerProduct_operatorNorm]
  nlinarith only [hu,hv,norm_nonneg (toLp 2 u : EuclideanSpace ℂ (Fin n)),
    norm_nonneg (toLp 2 v : EuclideanSpace ℂ (Fin n))]

theorem pencil_change_bound {n : ℕ} (hn : 1 ≤ n) (B : CMatrix n) (u v : Fin n → ℂ)
    (hB : ‖B‖ ≤ 2) (hu : ‖(toLp 2 u : EuclideanSpace ℂ (Fin n))‖ ≤ 1)
    (hv : ‖(toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ≤ 1)
    (t : ℂ) (ht : ‖t‖ ≤ 1) :
    ‖(B+t • outerProduct u v).charpoly.discr-B.charpoly.discr‖ ≤
      2*(8:ℝ)^(n*(n-1))*‖t‖ := by
  have hOuter := outer_norm_le_one u v hu hv
  have hCircle : ∀ z : ℂ,‖z‖=1 →
      ‖(pencilDiscriminantPolynomial B u v).eval z‖ ≤ (8:ℝ)^(n*(n-1)) := by
    intro z hz
    apply pencilDiscriminantPolynomial_norm_le_eight_pow hn B u v z
    have hNorm := norm_add_le B (z • outerProduct u v)
    rw [norm_smul,hz,one_mul] at hNorm
    linarith only [hNorm,hB,hOuter]
  have h := unit_disk_change (pencilDiscriminantPolynomial B u v) ((8:ℝ)^(n*(n-1))) hCircle t ht
  simpa only [pencilDiscriminantPolynomial_eval hn,pencilDiscriminantPolynomial_eval_zero hn,
    zero_smul,add_zero] using h

theorem starter_discriminant_retention {n : ℕ} (hn : 2 ≤ n) (B : CMatrix n)
    (u v : Fin n → ℂ) (hB : ‖B‖ ≤ 2)
    (hu : ‖(toLp 2 u : EuclideanSpace ℂ (Fin n))‖ ≤ 1)
    (hv : ‖(toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ≤ 1)
    (h G0 : ℝ) (hh : 0 < h) (hhOne : h < 1) (hG : 0 < G0)
    (hLower : G0 ≤ ‖B.charpoly.discr‖) :
    (1-1/(500*(n:ℝ)^3))*‖B.charpoly.discr‖ ≤
      ‖(B+(starterScale n h G0:ℂ) • outerProduct u v).charpoly.discr‖ := by
  let M : ℝ := (8:ℝ)^(n*(n-1))
  let sigma := starterScale n h G0
  let current := (B+(sigma:ℂ) • outerProduct u v).charpoly.discr
  have hn1 : 1 ≤ n := by omega
  have hN : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hM : 0 < M := by dsimp only [M];positivity
  have hs : 0 < sigma := starter_scale_positive n hn1 h G0 hh hG
  have hsOne : sigma < 1 := starter_scale_lt_one n hn1 h G0 hh hhOne
  have hComplex : ‖(sigma:ℂ)‖=sigma := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.le]
  have hError : ‖current-B.charpoly.discr‖ ≤ 2*M*sigma := by
    have h := pencil_change_bound hn1 B u v hB hu hv (sigma:ℂ) (by rw [hComplex];exact hsOne.le)
    simpa only [hComplex] using h
  have hSigma := (le_div_iff₀ (by positivity : (0:ℝ) < 1024*(n:ℝ)^3*M)).mp
    (starter_scale_le_discriminant n h G0)
  have hCost512 : (2*M*sigma)*(512*(n:ℝ)^3) ≤ G0 := by
    convert hSigma using 1 <;> dsimp only [sigma,M] <;> ring
  have hCost0 : 0 ≤ 2*M*sigma := by positivity
  have hCost500 : (2*M*sigma)*(500*(n:ℝ)^3) ≤ G0 :=
    (mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg (le_of_lt hN) 3] :
      500*(n:ℝ)^3 ≤ 512*(n:ℝ)^3) hCost0).trans hCost512
  have hLoss : ‖current-B.charpoly.discr‖ ≤ ‖B.charpoly.discr‖/(500*(n:ℝ)^3) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 500*(n:ℝ)^3)).mpr
    exact (mul_le_mul_of_nonneg_right hError (by positivity)).trans (hCost500.trans hLower)
  have hTriangle : ‖B.charpoly.discr‖ ≤ ‖current‖+‖current-B.charpoly.discr‖ := by
    calc
      _=‖current+(B.charpoly.discr-current)‖ := by congr 1;abel
      _≤‖current‖+‖B.charpoly.discr-current‖ := norm_add_le _ _
      _=‖current‖+‖current-B.charpoly.discr‖ := by rw [norm_sub_rev]
  change _ ≤ ‖current‖
  calc
    _=‖B.charpoly.discr‖-‖B.charpoly.discr‖/(500*(n:ℝ)^3) := by ring
    _≤‖B.charpoly.discr‖-‖current-B.charpoly.discr‖ := sub_le_sub_left hLoss _
    _≤‖current‖ := (sub_le_iff_le_add).mpr hTriangle

theorem starter_displacement {n : ℕ} (hn : 1 ≤ n) (B : CMatrix n)
    (u v : Fin n → ℂ) (hu : ‖(toLp 2 u : EuclideanSpace ℂ (Fin n))‖ ≤ 1)
    (hv : ‖(toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ≤ 1)
    (h G0 : ℝ) (hh : 0 < h) (hG : 0 < G0) :
    ‖B+(starterScale n h G0:ℂ) • outerProduct u v-B‖ ≤ h/(n:ℝ)^10 := by
  have hs := starter_scale_positive n hn h G0 hh hG
  have ho := outer_norm_le_one u v hu hv
  rw [add_sub_cancel_left,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.le]
  exact ((mul_le_mul_of_nonneg_left ho hs.le).trans_eq (mul_one _)).trans
    (starter_scale_le_radius n h G0)

end NLARootOldPoleDiscriminant
end
