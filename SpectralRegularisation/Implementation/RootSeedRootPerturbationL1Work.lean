module

public import SpectralRegularisation.Implementation.PolynomialCoefficientL1Work
public import SpectralRegularisation.Implementation.RootSeedPolynomialPerturbationWork

@[expose] public section

/-! Root-list perturbation in the existing coefficient L1 norm.
All norm algebra is reused from the checked PolynomialCoefficientL1Work;
the only new induction is the telescoping change of the linear factors. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedRootPerturbationL1
open Polynomial NLAPolynomialCoefficientL1 NLARootSeedPolynomialPerturbation

theorem coeffNorm_eq_coefficientNorm (p : ℂ[X]) :
    coeffNorm p=NLARootResidualCover.coefficientNorm p := by
  rfl

theorem linear_factor_norm_le (z : ℂ) :
    coeffNorm (X-C z) ≤ 1+‖z‖ := by
  simpa [coeffNorm_X,coeffNorm_C] using coeffNorm_sub_le X (C z)

theorem linearProduct_norm_bound (R : ℝ) (hR : 0 ≤ R) (zs : List ℂ) :
    (∀z ∈ zs,‖z‖ ≤ R) → coeffNorm (linearProduct zs) ≤ (1+R)^zs.length := by
  induction zs with
  | nil =>
    intro hz
    simp [linearProduct,coeffNorm_one]
  | cons z zs ih =>
    intro hz
    have hzn : ‖z‖ ≤ R := hz z (by simp)
    have hzs : ∀w ∈ zs,‖w‖ ≤ R := fun w hw=>hz w (by simp [hw])
    rw [linearProduct_cons]
    simp only [List.length_cons,pow_succ]
    calc
      _ ≤ coeffNorm (X-C z)*coeffNorm (linearProduct zs) := coeffNorm_mul_le _ _
      _ ≤ (1+R)*(1+R)^zs.length := mul_le_mul
        ((linear_factor_norm_le z).trans (by linarith)) (ih hzs)
        (coeffNorm_nonneg _) (by linarith)
      _ = (1+R)^zs.length*(1+R) := by ring

theorem paired_product_norm_bound (pairs : List (ℂ × ℂ)) (e : ℝ) (he : 0 ≤ e) :
    (∀p ∈ pairs,‖p.1‖ ≤ 3 ∧ ‖p.2‖ ≤ 3) →
    (∀p ∈ pairs,‖p.1-p.2‖ ≤ e) →
    coeffNorm (linearProduct (pairs.map Prod.fst)-linearProduct (pairs.map Prod.snd)) ≤
      (pairs.length:ℝ)*e*(4:ℝ)^pairs.length := by
  induction pairs with
  | nil =>
    intro hn hd
    simp [linearProduct,coeffNorm_zero]
  | cons p pairs ih =>
    intro hn hd
    have hp:=hn p (by simp)
    have hpd:=hd p (by simp)
    have ht : ∀q ∈ pairs,‖q.1‖ ≤ 3 ∧ ‖q.2‖ ≤ 3 :=
      fun q hq=>hn q (by simp [hq])
    have htd : ∀q ∈ pairs,‖q.1-q.2‖ ≤ e := fun q hq=>hd q (by simp [hq])
    have hi:=ih ht htd
    have hq : coeffNorm (linearProduct (pairs.map Prod.snd)) ≤ (4:ℝ)^pairs.length := by
      have h:=linearProduct_norm_bound 3 (by norm_num) (pairs.map Prod.snd) (by
        intro z hz
        obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hz
        exact (ht q hq).2)
      simpa only [List.length_map,show (1+3:ℝ)=4 by norm_num] using h
    have hdel : ‖p.2-p.1‖ ≤ e := by simpa only [norm_sub_rev] using hpd
    have hfac : coeffNorm (X-C p.1) ≤ 4 :=
      (linear_factor_norm_le p.1).trans (by linarith [hp.1])
    have hdecomp :
        linearProduct ((p::pairs).map Prod.fst)-linearProduct ((p::pairs).map Prod.snd)=
          (X-C p.1)*(linearProduct (pairs.map Prod.fst)-linearProduct (pairs.map Prod.snd))+
            C (p.2-p.1)*linearProduct (pairs.map Prod.snd) := by
      simp only [List.map_cons,linearProduct_cons,Polynomial.C_sub]
      ring
    rw [hdecomp]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,pow_succ]
    calc
      _ ≤ coeffNorm ((X-C p.1)*(linearProduct (pairs.map Prod.fst)-linearProduct (pairs.map Prod.snd)))+
          coeffNorm (C (p.2-p.1)*linearProduct (pairs.map Prod.snd)) := coeffNorm_add_le _ _
      _ ≤ coeffNorm (X-C p.1)*
          coeffNorm (linearProduct (pairs.map Prod.fst)-linearProduct (pairs.map Prod.snd))+
          ‖p.2-p.1‖*coeffNorm (linearProduct (pairs.map Prod.snd)) := by
        rw [coeffNorm_C_mul]
        exact add_le_add (coeffNorm_mul_le _ _) le_rfl
      _ ≤ 4*((pairs.length:ℝ)*e*(4:ℝ)^pairs.length)+e*(4:ℝ)^pairs.length :=
        add_le_add (mul_le_mul hfac hi (coeffNorm_nonneg _) (by norm_num))
          (mul_le_mul hdel hq (coeffNorm_nonneg _) he)
      _ ≤ ((pairs.length:ℝ)+1)*e*((4:ℝ)^pairs.length*4) := by
        nlinarith [mul_nonneg he (pow_nonneg (by norm_num : (0:ℝ) ≤ 4) pairs.length)]

theorem paired_product_coefficientNorm_bound (pairs : List (ℂ × ℂ)) (e : ℝ) (he : 0 ≤ e)
    (hn : ∀p ∈ pairs,‖p.1‖ ≤ 3 ∧ ‖p.2‖ ≤ 3)
    (hd : ∀p ∈ pairs,‖p.1-p.2‖ ≤ e) :
    NLARootResidualCover.coefficientNorm
      (linearProduct (pairs.map Prod.fst)-linearProduct (pairs.map Prod.snd)) ≤
        (pairs.length:ℝ)*e*(4:ℝ)^pairs.length := by
  rw [←coeffNorm_eq_coefficientNorm]
  exact paired_product_norm_bound pairs e he hn hd

end NLARootSeedRootPerturbationL1
end
