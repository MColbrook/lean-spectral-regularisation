module

public import SpectralRegularisation.Implementation.PolynomialCoefficientL1Work

@[expose] public section

/-! Finite coefficient transport and the elementary radius-two barrier.
No root matching, convergence theorem or runtime claim is used. -/
noncomputable section
set_option autoImplicit false
namespace NLAFactorCoefficientGeometry
open Polynomial NLAPolynomialCoefficientL1
open scoped BigOperators

theorem coeffNorm_eq_range (p : ℂ[X]) (N : ℕ) (h : p.natDegree < N) :
    coeffNorm p=∑ j∈Finset.range N,‖p.coeff j‖ := by
  classical
  apply Polynomial.sum_eq_of_subset (p:=p) (fun _ (a : ℂ)=>‖a‖) (by intro i;exact norm_zero)
  intro j hj
  exact Finset.mem_range.mpr ((le_natDegree_of_ne_zero (mem_support_iff.mp hj)).trans_lt h)

theorem coeffNorm_le_count_mul (p : ℂ[X]) (N : ℕ) (e : ℝ)
    (h : p.natDegree < N) (he : ∀ j<N,‖p.coeff j‖ ≤ e) : coeffNorm p ≤ N*e := by
  rw [coeffNorm_eq_range p N h]
  calc
    (∑ j∈Finset.range N,‖p.coeff j‖) ≤ ∑ _j∈Finset.range N,e :=
      Finset.sum_le_sum fun j hj=>he j (Finset.mem_range.mp hj)
    _=N*e := by simp

theorem coeffNorm_reflect (n : ℕ) (p : ℂ[X]) : coeffNorm (p.reflect n)=coeffNorm p := by
  classical
  simp only [coeffNorm,Polynomial.sum_def,reflect_support]
  rw [Finset.sum_image]
  · simp only [coeff_reflect,revAt_invol]
  · intro i _ j _ hij
    exact (revAt n).injective hij

def affineBack (k : ℕ) (c r : ℂ) (p : ℂ[X]) : ℂ[X] :=
  ∑ j∈Finset.range (k+1),C (p.coeff j*r^(k-j))*(X-C c)^j

theorem affineBack_sub (k : ℕ) (c r : ℂ) (p q : ℂ[X]) :
    affineBack k c r (p-q)=affineBack k c r p-affineBack k c r q := by
  simp [affineBack,sub_mul,Finset.sum_sub_distrib]

theorem affineBack_norm_le (k : ℕ) (c r : ℂ) (p : ℂ[X])
    (hp : p.natDegree ≤ k) (hc : ‖c‖ ≤ 16) (hr : ‖r‖ ≤ 16) :
    coeffNorm (affineBack k c r p) ≤ 32^k*coeffNorm p := by
  have hb : coeffNorm (X-C c) ≤ 32 := by
    have h:=coeffNorm_sub_le X (C c)
    rw [coeffNorm_X,coeffNorm_C] at h
    linarith
  unfold affineBack
  apply (coeffNorm_sum_le _ _).trans
  calc
    (∑ j∈Finset.range (k+1),coeffNorm (C (p.coeff j*r^(k-j))*(X-C c)^j)) ≤ 
        ∑ j∈Finset.range (k+1),‖p.coeff j‖*32^k := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j ≤ k := by simpa using Finset.mem_range.mp hj
      rw [coeffNorm_C_mul,norm_mul,norm_pow]
      have hpow : ‖r‖^(k-j)*coeffNorm ((X-C c)^j) ≤ (32:ℝ)^k := by
        calc
          ‖r‖^(k-j)*coeffNorm ((X-C c)^j) ≤ 32^(k-j)*32^j :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg r) (by linarith : ‖r‖ ≤ 32) _)
              ((coeffNorm_pow_le _ j).trans (pow_le_pow_left₀ (coeffNorm_nonneg _) hb _))
              (coeffNorm_nonneg _) (by positivity)
          _=32^k := by rw [←pow_add,Nat.sub_add_cancel hjk]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpow (norm_nonneg (p.coeff j))
    _=32^k*coeffNorm p := by
      rw [←Finset.sum_mul,←coeffNorm_eq_range p (k+1) (by omega)]
      ring

theorem affineBack_error_le (k : ℕ) (c r : ℂ) (p q : ℂ[X])
    (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ k) (hc : ‖c‖ ≤ 16) (hr : ‖r‖ ≤ 16) :
    coeffNorm (affineBack k c r p-affineBack k c r q) ≤ 32^k*coeffNorm (p-q) := by
  rw [←affineBack_sub]
  exact affineBack_norm_le k c r (p-q) ((natDegree_sub_le _ _).trans (max_le hp hq)) hc hr

theorem eval_norm_le_degree (p : ℂ[X]) (z : ℂ) (k : ℕ)
    (hp : p.natDegree ≤ k) (hz : 1 ≤ ‖z‖) : ‖p.eval z‖ ≤ coeffNorm p*‖z‖^k := by
  classical
  rw [eval_eq_sum,Polynomial.sum_def]
  apply (norm_sum_le _ _).trans
  calc
    (∑ j∈p.support,‖p.coeff j*z^j‖) ≤ ∑ j∈p.support,‖p.coeff j‖*‖z‖^k := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz
        ((le_natDegree_of_ne_zero (mem_support_iff.mp hj)).trans hp)) (norm_nonneg _)
    _=coeffNorm p*‖z‖^k := by rw [←Finset.sum_mul];rfl

theorem rootProduct_natDegree_le {m : ℕ} (a : Fin m→ℂ) :
    (∏ i,(X-C (a i))).natDegree ≤ m := by
  simpa using natDegree_prod_le Finset.univ (fun i : Fin m=>X-C (a i))

theorem rootProduct_eval_lower {m : ℕ} (a : Fin m→ℂ) (ha : ∀ i,‖a i‖ ≤ 1)
    (z : ℂ) (hz : 2 ≤ ‖z‖) : (‖z‖/2)^m ≤ ‖(∏ i,(X-C (a i))).eval z‖ := by
  have hi : ∀ i,‖z‖/2 ≤ ‖z-a i‖ := by
    intro i
    have h:=norm_sub_norm_le z (a i)
    linarith [ha i]
  have hprod : (∏ _i : Fin m,‖z‖/2) ≤ ∏ i : Fin m,‖z-a i‖ :=
    Finset.prod_le_prod₀ (s:=Finset.univ) (fun _ _=>by positivity) (fun i _=>hi i)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    eval_prod,eval_sub,eval_X,eval_C,norm_prod] using hprod

theorem perturbed_root_norm_lt_two {m : ℕ} (a : Fin m→ℂ) (ha : ∀ i,‖a i‖ ≤ 1)
    (q : ℂ[X]) (hq : q.natDegree ≤ m)
    (hSmall : coeffNorm ((∏ i,(X-C (a i)))-q)*2^m<1)
    (z : ℂ) (hz : q.IsRoot z) : ‖z‖<2 := by
  by_contra hn
  have hz2 : 2 ≤ ‖z‖ := le_of_not_gt hn
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hpos : 0<‖z‖^m := pow_pos (by linarith) _
  let F : ℂ[X]:=∏ i,(X-C (a i))
  have hdeg : (F-q).natDegree ≤ m :=
    (natDegree_sub_le _ _).trans (max_le (rootProduct_natDegree_le a) hq)
  have heval : (F-q).eval z=F.eval z := by simp [eval_sub,IsRoot.def.mp hz]
  have hupper:=eval_norm_le_degree (F-q) z m hdeg hz1
  rw [heval] at hupper
  have hlower:=rootProduct_eval_lower a ha z hz2
  change (‖z‖/2)^m ≤ ‖F.eval z‖ at hlower
  have hscale : ‖z‖^m ≤ coeffNorm (F-q)*‖z‖^m*2^m := by
    have h:=hlower.trans hupper
    rw [div_pow] at h
    exact (div_le_iff₀ (by positivity : (0:ℝ)<2^m)).mp h
  have hstrict:=mul_lt_mul_of_pos_right hSmall hpos
  change coeffNorm (F-q)*2^m*‖z‖^m<1*‖z‖^m at hstrict
  nlinarith

end NLAFactorCoefficientGeometry
end
