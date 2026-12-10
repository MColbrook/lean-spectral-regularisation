module

public import SpectralRegularisation.Implementation.RootSeedPolePrecisionNatWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedPolePrecision

theorem scaled_half_power_le (a b c : ℕ) (h : a+c ≤ b) :
    (2:ℝ)^a*(1/2:ℝ)^b ≤ (1/2:ℝ)^c := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  have hCancel : (2:ℝ)^a*(1/2:ℝ)^a=1 := by
    rw [←mul_pow]
    norm_num
  rw [pow_add,pow_add]
  calc
    _=((2:ℝ)^a*(1/2:ℝ)^a)*((1/2:ℝ)^c*(1/2:ℝ)^r) := by ring
    _=(1/2:ℝ)^c*(1/2:ℝ)^r := by rw [hCancel,one_mul]
    _ ≤ (1/2:ℝ)^c := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))

theorem root_prefactor_bound (n : ℕ) :
    ((n+1:ℕ):ℝ)*(2:ℝ)^n ≤ (2:ℝ)^(2*n) := by
  have hn : ((n+1:ℕ):ℝ) ≤ (2:ℝ)^n := by exact_mod_cast successor_le_two_pow n
  calc
    _ ≤ (2:ℝ)^n*(2:ℝ)^n := mul_le_mul_of_nonneg_right hn (by positivity)
    _=(2:ℝ)^(2*n) := by rw [←pow_add]; congr 1; omega

theorem jitter_prefactor_bound (n : ℕ) :
    (n:ℝ)^2*(4:ℝ)^n ≤ (2:ℝ)^(4*n) := by
  have hn : (n:ℝ) ≤ (2:ℝ)^n := by
    exact_mod_cast (Nat.le_succ n).trans (successor_le_two_pow n)
  have hsq : (n:ℝ)^2 ≤ ((2:ℝ)^n)^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hn)
      (add_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n) (Nat.cast_nonneg n))
    nlinarith
  have h4 : (4:ℝ)^n=(2:ℝ)^(2*n) := by norm_num [pow_mul]
  calc
    _ ≤ ((2:ℝ)^n)^2*(4:ℝ)^n := mul_le_mul_of_nonneg_right hsq (by positivity)
    _=(2:ℝ)^(4*n) := by
      rw [h4,←pow_mul,←pow_add]
      congr 1
      omega

theorem root_error_term_bound (n L : ℕ) (hn : 2 ≤ n) :
    ((n+1:ℕ):ℝ)*(2:ℝ)^n*(1/2:ℝ)^((256*n*(L+1))^8) ≤
      (1/2:ℝ)^(18*n*n*(L+1)+2) := by
  calc
    _ ≤ (2:ℝ)^(2*n)*(1/2:ℝ)^((256*n*(L+1))^8) :=
      mul_le_mul_of_nonneg_right (root_prefactor_bound n) (by positivity)
    _ ≤ _ := scaled_half_power_le _ _ _ (root_term_margin n L hn)

theorem jitter_error_term_bound (n L : ℕ) (hn : 2 ≤ n) :
    (n:ℝ)^2*(1/2:ℝ)^(64*n*n*(L+1))*(4:ℝ)^n ≤
      (1/2:ℝ)^(18*n*n*(L+1)+2) := by
  calc
    _=((n:ℝ)^2*(4:ℝ)^n)*(1/2:ℝ)^(64*n*n*(L+1)) := by ring
    _ ≤ (2:ℝ)^(4*n)*(1/2:ℝ)^(64*n*n*(L+1)) :=
      mul_le_mul_of_nonneg_right (jitter_prefactor_bound n) (by positivity)
    _ ≤ _ := scaled_half_power_le _ _ _ (jitter_term_margin n L hn)

theorem combined_coefficient_error_bound (n L : ℕ) (hn : 2 ≤ n) :
    ((n+1:ℕ):ℝ)*(2:ℝ)^n*(1/2:ℝ)^((256*n*(L+1))^8)+
      (n:ℝ)^2*(1/2:ℝ)^(64*n*n*(L+1))*(4:ℝ)^n ≤
        (1/2:ℝ)^(18*n*n*(L+1)) := by
  have hr := root_error_term_bound n L hn
  have hj := jitter_error_term_bound n L hn
  have hp : 0 ≤ (1/2:ℝ)^(18*n*n*(L+1)) := by positivity
  rw [pow_add] at hr hj
  norm_num at hr hj
  push_cast at hr hj ⊢
  nlinarith

theorem eta_lower_bound (n L : ℕ) (delta : ℝ) (hn : 2 ≤ n) (hd : 0 < delta)
    (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) : (1/2:ℝ)^L ≤ delta/128 := by
  have hnReal : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hMul : 64*(n:ℝ) ≤ (2:ℝ)^L*delta := (div_le_iff₀ hd).mp hCover
  have hScaled := mul_le_mul_of_nonneg_left hMul (by positivity : 0 ≤ (1/2:ℝ)^L)
  have hCancel : (1/2:ℝ)^L*(2:ℝ)^L=1 := by rw [←mul_pow]; norm_num
  have hBound : (1/2:ℝ)^L*(64*(n:ℝ)) ≤ delta := by
    calc
      _ ≤ (1/2:ℝ)^L*((2:ℝ)^L*delta) := hScaled
      _=delta := by rw [←mul_assoc,hCancel,one_mul]
  have hHalf : 0 ≤ (1/2:ℝ)^L := by positivity
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 128)).mpr
  nlinarith

theorem inverse_threshold_budget (n L : ℕ) (delta : ℝ) (hn : 2 ≤ n) (hd : 0 < delta)
    (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) :
    (2:ℝ)^(17*n*n*(L+1))*(1/2:ℝ)^(18*n*n*(L+1)) ≤ delta/8 := by
  have hDelta : (1/2:ℝ)^L ≤ delta := by
    have hh := eta_lower_bound n L delta hn hd hCover
    nlinarith
  calc
    _ ≤ (1/2:ℝ)^(L+3) := scaled_half_power_le _ _ _ (threshold_margin n L hn)
    _=(1/2:ℝ)^L/8 := by norm_num [pow_add,div_eq_mul_inv]
    _ ≤ delta/8 := div_le_div_of_nonneg_right hDelta (by norm_num)

end NLARootSeedPolePrecision
end
