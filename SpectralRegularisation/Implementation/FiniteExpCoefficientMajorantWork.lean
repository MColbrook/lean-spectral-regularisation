module

public import SpectralRegularisation.Implementation.PolynomialCoefficientL1Work
public import SpectralRegularisation.Implementation.FiniteFormalExpSumWork

@[expose] public section

/-! Entirely finite exponential perturbation in the coefficient ℓ1 norm.
The imported exact finite identity receives zero repeated proof credit.
No Real.exp, infinite convergence, numerical or runtime oracle is used. -/
noncomputable section
set_option autoImplicit false
namespace NLAFiniteExpCoefficientMajorant
open Polynomial NLAPolynomialCoefficientL1 NLAFiniteFormalExpSum NLAFormalLogExp
open scoped BigOperators

theorem factorial_inverse_norm_le_one (j : ℕ) : ‖((j.factorial:ℂ)⁻¹)‖≤1 := by
  have hj : (1:ℝ)≤(j.factorial:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos j)
  have hnorm : (1:ℝ)≤‖(j.factorial:ℂ)‖ := by simpa using hj
  rw [norm_inv,inv_eq_one_div]
  apply (div_le_iff₀ (by linarith : 0<‖(j.factorial:ℂ)‖)).2
  simpa only [one_mul] using hnorm

theorem finiteExp_sub_one_bound (n : ℕ) (delta : ℂ[X]) (hSmall : coeffNorm delta≤1/2) :
    coeffNorm (finiteExpPolynomial (n+1) delta-1)≤2*coeffNorm delta := by
  have hsum : finiteExpPolynomial (n+1) delta-1=
      ∑ j∈Finset.range n,C (((j+1).factorial:ℂ)⁻¹)*delta^(j+1) := by
    unfold finiteExpPolynomial
    rw [Finset.sum_range_succ']
    simp
  rw [hsum]
  apply (coeffNorm_sum_le _ _).trans
  calc
    (∑ j∈Finset.range n,coeffNorm (C (((j+1).factorial:ℂ)⁻¹)*delta^(j+1)))≤
        ∑ j∈Finset.range n,coeffNorm delta^(j+1) := by
      apply Finset.sum_le_sum
      intro j _
      rw [coeffNorm_C_mul]
      calc
        ‖(((j+1).factorial:ℂ)⁻¹)‖*coeffNorm (delta^(j+1))≤coeffNorm (delta^(j+1)) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (factorial_inverse_norm_le_one (j+1)) (coeffNorm_nonneg (delta^(j+1)))
        _≤coeffNorm delta^(j+1) := coeffNorm_pow_le delta (j+1)
    _≤2*coeffNorm delta := finite_geometric_tail (coeffNorm delta) (coeffNorm_nonneg delta) hSmall n

theorem trunc_norm_le (n : ℕ) (p : ℂ[X]) : coeffNorm (PowerSeries.trunc n (p:PowerSeries ℂ))≤coeffNorm p := by
  apply coeffNorm_le_of_coeff_le
  intro i
  rw [PowerSeries.coeff_trunc]
  split_ifs with hi
  · simp
  · simpa only [norm_zero] using norm_nonneg (p.coeff i)

theorem finite_expOf_sub_one_bound (n : ℕ) (delta : ℂ[X]) (hZero : delta.coeff 0=0)
    (hSmall : coeffNorm delta≤1/2) :
    coeffNorm (PowerSeries.trunc (n+1) (expOf (delta:PowerSeries ℂ))-1)≤2*coeffNorm delta := by
  let P:=finiteExpPolynomial (n+1) delta
  have hCast : ((P-1:ℂ[X]):PowerSeries ℂ)=(P:PowerSeries ℂ)-1 := by simp
  have heq : PowerSeries.trunc (n+1) (expOf (delta:PowerSeries ℂ))-1=
      PowerSeries.trunc (n+1) ((P-1:ℂ[X]):PowerSeries ℂ) := by
    rw [hCast,PowerSeries.trunc_sub,PowerSeries.trunc_one,trunc_expOf_eq_finite (n+1) delta hZero]
  rw [heq]
  exact (trunc_norm_le (n+1) (P-1)).trans (finiteExp_sub_one_bound n delta hSmall)

theorem exp_trunc_perturbation (n : ℕ) (g h F : ℂ[X])
    (hg : g.coeff 0=0) (hh : h.coeff 0=0)
    (hTarget : PowerSeries.trunc (n+1) (expOf (g:PowerSeries ℂ))=F)
    (hSmall : coeffNorm (h-g)≤1/2) :
    coeffNorm (PowerSeries.trunc (n+1) (expOf (h:PowerSeries ℂ))-F)≤
      2*coeffNorm F*coeffNorm (h-g) := by
  let delta:=h-g
  let P:=finiteExpPolynomial (n+1) delta
  have hDelta : delta.coeff 0=0 := by simp [delta,hg,hh]
  have hg0 : PowerSeries.constantCoeff (g:PowerSeries ℂ)=0 := by simpa using hg
  have hd0 : PowerSeries.constantCoeff (delta:PowerSeries ℂ)=0 := by simpa using hDelta
  have hPoly : h=g+delta := by dsimp [delta];ring
  have hPS : (h:PowerSeries ℂ)=(g:PowerSeries ℂ)+(delta:PowerSeries ℂ) := by
    simpa using congrArg (fun p : ℂ[X]=>(p:PowerSeries ℂ)) hPoly
  have hExp : expOf (h:PowerSeries ℂ)=expOf (g:PowerSeries ℂ)*expOf (delta:PowerSeries ℂ) := by
    rw [hPS,expOf_add _ _ hg0 hd0]
  have hJet : PowerSeries.trunc (n+1) (expOf (h:PowerSeries ℂ))=
      PowerSeries.trunc (n+1) ((F*P:ℂ[X]):PowerSeries ℂ) := by
    calc
      PowerSeries.trunc (n+1) (expOf (h:PowerSeries ℂ))=
          PowerSeries.trunc (n+1) (expOf (g:PowerSeries ℂ)*expOf (delta:PowerSeries ℂ)) := by rw [hExp]
      _=PowerSeries.trunc (n+1)
          ((PowerSeries.trunc (n+1) (expOf (g:PowerSeries ℂ)):PowerSeries ℂ)*expOf (delta:PowerSeries ℂ)) :=
        (PowerSeries.trunc_trunc_mul _ _).symm
      _=PowerSeries.trunc (n+1) ((F:PowerSeries ℂ)*expOf (delta:PowerSeries ℂ)) := by rw [hTarget]
      _=PowerSeries.trunc (n+1)
          ((F:PowerSeries ℂ)*(PowerSeries.trunc (n+1) (expOf (delta:PowerSeries ℂ)):PowerSeries ℂ)) :=
        (PowerSeries.trunc_mul_trunc _ _).symm
      _=PowerSeries.trunc (n+1)
          ((F:PowerSeries ℂ)*(PowerSeries.trunc (n+1) (P:PowerSeries ℂ):PowerSeries ℂ)) := by
        rw [trunc_expOf_eq_finite (n+1) delta hDelta]
      _=PowerSeries.trunc (n+1) ((F:PowerSeries ℂ)*(P:PowerSeries ℂ)) := PowerSeries.trunc_mul_trunc _ _
      _=PowerSeries.trunc (n+1) ((F*P:ℂ[X]):PowerSeries ℂ) := by simp
  have hSelf : PowerSeries.trunc (n+1) (F:PowerSeries ℂ)=F := by
    simpa only [hTarget] using PowerSeries.trunc_trunc (n:=n+1) (expOf (g:PowerSeries ℂ))
  have hDiff : PowerSeries.trunc (n+1) (expOf (h:PowerSeries ℂ))-F=
      PowerSeries.trunc (n+1) ((F*(P-1):ℂ[X]):PowerSeries ℂ) := by
    rw [hJet]
    have hCast : ((F*(P-1):ℂ[X]):PowerSeries ℂ)=((F*P:ℂ[X]):PowerSeries ℂ)-(F:PowerSeries ℂ) := by
      simp [mul_sub]
    rw [hCast,PowerSeries.trunc_sub,hSelf]
  rw [hDiff]
  calc
    coeffNorm (PowerSeries.trunc (n+1) ((F*(P-1):ℂ[X]):PowerSeries ℂ))≤coeffNorm (F*(P-1)) :=
      trunc_norm_le (n+1) (F*(P-1))
    _≤coeffNorm F*coeffNorm (P-1) := coeffNorm_mul_le F (P-1)
    _≤coeffNorm F*(2*coeffNorm delta) := mul_le_mul_of_nonneg_left
      (finiteExp_sub_one_bound n delta hSmall) (coeffNorm_nonneg F)
    _=2*coeffNorm F*coeffNorm (h-g) := by dsimp [delta];ring

end NLAFiniteExpCoefficientMajorant
end
