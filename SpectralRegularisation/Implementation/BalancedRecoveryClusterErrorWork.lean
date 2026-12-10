module

public import SpectralRegularisation.Implementation.BalancedRecoveryResidualBudgetWork
public import SpectralRegularisation.Implementation.FactorCoefficientGeometryWork
public import SpectralRegularisation.Implementation.BrentKungTraceFunctionalWork

@[expose] public section

/-! Multiplicity-preserving finite cluster replacement; no root table is executed. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryClusterError
open Polynomial NLAPolynomialCoefficientL1 NLAFactorCoefficientGeometry
  NLABalancedRecoveryResidualBudget NLABrentKungTraceFunctional
open scoped BigOperators

theorem product_perturbation_three {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (p q : ι→ℂ[X]) (d : ℝ) (hd : 0 ≤ d)
    (hp : ∀ i∈s,coeffNorm (p i) ≤ 3) (hq : ∀ i∈s,coeffNorm (q i) ≤ 3)
    (he : ∀ i∈s,coeffNorm (p i-q i) ≤ d) :
    coeffNorm ((∏ i∈s,p i)-(∏ i∈s,q i)) ≤ s.card*d*3^s.card := by
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm_zero]
  | @insert i s hi ih =>
    have hps : coeffNorm (∏ j∈s,p j) ≤ (3:ℝ)^s.card := by
      apply (coeffNorm_prod_le _ _).trans
      simpa using Finset.prod_le_prod₀ (s:=s) (fun j _=>coeffNorm_nonneg _) (fun j hj=>hp j (Finset.mem_insert_of_mem hj))
    have hIH:=ih (fun j hj=>hp j (Finset.mem_insert_of_mem hj))
      (fun j hj=>hq j (Finset.mem_insert_of_mem hj))
      (fun j hj=>he j (Finset.mem_insert_of_mem hj))
    have hpi:=he i (Finset.mem_insert_self _ _)
    have hqi:=hq i (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    have hEq : p i*(∏ j∈s,p j)-q i*(∏ j∈s,q j)=
        (p i-q i)*(∏ j∈s,p j)+q i*((∏ j∈s,p j)-(∏ j∈s,q j)) := by ring
    rw [hEq]
    apply (coeffNorm_add_le _ _).trans
    apply (add_le_add
      ((coeffNorm_mul_le _ _).trans (mul_le_mul hpi hps (coeffNorm_nonneg _) hd))
      ((coeffNorm_mul_le _ _).trans (mul_le_mul hqi hIH (coeffNorm_nonneg _) (by norm_num)))).trans
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,pow_succ]
    nlinarith [show 0 ≤ d*(3:ℝ)^s.card by positivity]

theorem cluster_factor_error (bits m k : ℕ) (hk : k ≤ m) (a : Fin k→ℂ)
    (ha : ∀ i,‖a i‖ ≤ 1) (c : ℂ) (hc : ‖c‖ ≤ 2)
    (hClose : ∀ i,‖a i-c‖ ≤ (1/2:ℝ)^(bits+20*m+20)/2) :
    coeffNorm ((X-C c)^k-rootPolynomial a) ≤
      (2:ℝ)^(4*m)*(1/2:ℝ)^(bits+20*m+20) := by
  classical
  let e:ℝ:=(1/2:ℝ)^(bits+20*m+20)
  have hroot : ∀ i:Fin k,coeffNorm (X-C (a i)) ≤ 3 := by
    intro i
    have h:=coeffNorm_sub_le X (C (a i));rw [coeffNorm_X,coeffNorm_C] at h
    linarith [ha i]
  have hcNorm : coeffNorm (X-C c) ≤ 3 := by
    have h:=coeffNorm_sub_le X (C c);rw [coeffNorm_X,coeffNorm_C] at h
    linarith
  have hdiff : ∀ i:Fin k,coeffNorm ((X-C (a i))-(X-C c)) ≤ e/2 := by
    intro i
    have hEq : (X-C (a i))-(X-C c)=C (c-a i) := by simp only [map_sub];ring
    rw [hEq,coeffNorm_C,norm_sub_rev]
    exact hClose i
  have h:=product_perturbation_three Finset.univ (fun i:Fin k=>X-C (a i))
    (fun _=>X-C c) (e/2) (by dsimp [e];positivity)
    (fun i _=>hroot i) (fun _ _=>hcNorm) (fun i _=>hdiff i)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  rw [←neg_sub (rootPolynomial a) ((X-C c)^k),coeffNorm_neg]
  apply h.trans
  have hkm : (k:ℝ) ≤ (2:ℝ)^m := by
    have hm : (m:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast NLABalancedRecoveryErrorBudget.nat_le_two_pow m
    exact (by exact_mod_cast hk : (k:ℝ) ≤ m).trans hm
  have hpow : (3:ℝ)^k ≤ (2:ℝ)^(2*m) := by
    calc
      (3:ℝ)^k ≤ (4:ℝ)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ (4:ℝ)^m := pow_le_pow_right₀ (by norm_num) hk
      _=(2:ℝ)^(2*m) := by rw [pow_mul];norm_num
  calc
    (k:ℝ)*(e/2)*3^k ≤ (2:ℝ)^m*(e/2)*2^(2*m) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hkm (by dsimp [e];positivity)) hpow (by positivity) (by dsimp [e];positivity)
    _ ≤ (2:ℝ)^(4*m)*e := by
      have hpow : (2:ℝ)^(m+2*m) ≤ 2^(4*m) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_add] at hpow
      have he : 0 ≤ e := by dsimp [e];positivity
      calc
        (2:ℝ)^m*(e/2)*2^(2*m)=(2^m*2^(2*m)*e)/2 := by ring
        _ ≤ 2^m*2^(2*m)*e := by
          have hnon : (0:ℝ) ≤ 2^m*2^(2*m)*e := by positivity
          linarith only [hnon]
        _ ≤ 2^(4*m)*e := mul_le_mul_of_nonneg_right hpow he

theorem cluster_monic_degree (k : ℕ) (c : ℂ) :
    ((X-C c)^k).Monic ∧ ((X-C c)^k).natDegree=k := by
  exact ⟨(monic_X_sub_C c).pow k,by simp⟩

theorem cluster_root_norm (bits m k : ℕ) (hk : k ≤ m) (a : Fin k→ℂ)
    (ha : ∀ i,‖a i‖ ≤ 1) (c : ℂ) (hc : ‖c‖ ≤ 2)
    (hClose : ∀ i,‖a i-c‖ ≤ (1/2:ℝ)^(bits+20*m+20)/2)
    (z : ℂ) (hz : ((X-C c)^k).IsRoot z) : ‖z‖<2 := by
  apply perturbed_root_norm_lt_two a ha _ (le_of_eq (cluster_monic_degree k c).2) _ z hz
  change coeffNorm (rootPolynomial a-(X-C c)^k)*2^k<1
  rw [←neg_sub ((X-C c)^k) (rootPolynomial a),coeffNorm_neg]
  exact (mul_le_mul_of_nonneg_right (cluster_factor_error bits m k hk a ha c hc hClose) (by positivity)).trans_lt
    (factor_radius_margin bits m k hk)

end NLABalancedRecoveryClusterError
end
