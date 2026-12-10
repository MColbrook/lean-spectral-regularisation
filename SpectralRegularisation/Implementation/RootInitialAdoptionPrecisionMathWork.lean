module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialParametersWork
public import SpectralRegularisation.Implementation.LocalIterationRootPrecisionProgramWork

@[expose] public section

/-! Exact precision margins for later basis correction. The dyadic eta
floor follows from the original computed parameter domain. Doubling the
existing bit request suffices for eta*H^(-100n), by reusing the proved
H^(-60n) matching bound at H^2. These are mathematical consumers; the
executed doubled-precision root wrapper is a separate producer. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialAdoptionPrecision
open NLARootLocalStagePotential NLALocalIterationRootPrecisionProgram

theorem natural_le_two_power (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    have hp : 0<2^n := by positivity
    omega

theorem eta_dyadic_lower (p : Parameters) :
    ((2:ℝ)^exponent p.n p.L)⁻¹ ≤ eta p := by
  have hn : (0:ℝ)<p.n := by exact_mod_cast (by have:=p.order;omega : 0<p.n)
  have hL : (0:ℝ)<p.L := by exact_mod_cast (by have:=p.level_positive;omega : 0<p.L)
  have hnat : 24+p.n+2*p.L ≤ exponent p.n p.L := by
    have hbase : 24+p.n+2*p.L ≤ 256*p.n*(p.L+1) := by
      have hnL := Nat.mul_le_mul_right p.L p.order
      have hn1 := p.order
      nlinarith
    exact hbase.trans (le_self_pow₀ (by have:=p.order;omega)
      (by decide : (8:ℕ) ≠ 0))
  have hnPow : (p.n:ℝ) ≤ (2:ℝ)^p.n := by exact_mod_cast natural_le_two_power p.n
  have hLPow : (p.L:ℝ) ≤ (2:ℝ)^p.L := by exact_mod_cast natural_le_two_power p.L
  have hPower : (2:ℝ)^24*(p.n:ℝ)*(p.L:ℝ)*(2:ℝ)^p.L ≤ (2:ℝ)^exponent p.n p.L := by
    calc
      _ ≤ (2:ℝ)^24*(2:ℝ)^p.n*(2:ℝ)^p.L*(2:ℝ)^p.L := by gcongr
      _ = (2:ℝ)^(24+p.n+2*p.L) := by
        rw [show 24+p.n+2*p.L=(24+p.n)+p.L+p.L by omega,pow_add,pow_add,pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hnat
  have hCover := (div_le_iff₀ p.delta_positive).mp p.level_cover
  have hden : 0<(2:ℝ)^30*(p.n:ℝ)^2*(p.L:ℝ) := by positivity
  have hExp : 0<(2:ℝ)^exponent p.n p.L := by positivity
  unfold eta
  apply (le_div_iff₀ hden).2
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ hExp).2
  calc
    (2:ℝ)^30*(p.n:ℝ)^2*(p.L:ℝ) =
        (64*(p.n:ℝ))*((2:ℝ)^24*(p.n:ℝ)*(p.L:ℝ)) := by norm_num;ring
    _ ≤ ((2:ℝ)^p.L*p.delta)*((2:ℝ)^24*(p.n:ℝ)*(p.L:ℝ)) :=
      mul_le_mul_of_nonneg_right hCover (by positivity)
    _ = p.delta*((2:ℝ)^24*(p.n:ℝ)*(p.L:ℝ)*(2:ℝ)^p.L) := by ring
    _ ≤ p.delta*(2:ℝ)^exponent p.n p.L :=
      mul_le_mul_of_nonneg_left hPower (le_of_lt p.delta_positive)

theorem doubled_request_dominates (n L : ℕ) :
    NLALocalIterationRootMatchingPrecision.request n (2*exponent n L) ≤ 2*requestedBits n L := by
  unfold NLALocalIterationRootMatchingPrecision.request requestedBits
  generalize exponent n L=T
  have hn : n ≤ n*n := Nat.le_mul_self n
  have hT : n*T ≤ n*n*T := Nat.mul_le_mul_right T hn
  nlinarith only [hn,hT,Nat.zero_le (n*n*T),Nat.zero_le (n*n)]

theorem matching_error_120 (n T bits : ℕ) (hn : 0<n) (H : ℝ) (hH : 0<H)
    (hN : (n:ℝ) ≤ (2:ℝ)^T) (hCap : H ≤ (2:ℝ)^T)
    (hb : NLALocalIterationRootMatchingPrecision.request n (2*T) ≤ bits) :
    8*(n:ℝ)*((2:ℝ)^n*(1/2:ℝ)^bits)^((n:ℝ)⁻¹) ≤ (H^(120*n))⁻¹ := by
  have hN2 : (n:ℝ) ≤ (2:ℝ)^(2*T) :=
    hN.trans (pow_le_pow_right₀ (by norm_num) (by omega : T ≤ 2*T))
  have hCap2 : H^2 ≤ (2:ℝ)^(2*T) := by
    calc
      _ ≤ ((2:ℝ)^T)^2 := pow_le_pow_left₀ (le_of_lt hH) hCap 2
      _ = _ := by rw [←pow_mul];congr 1;omega
  have h:=NLALocalIterationRootMatchingPrecision.matching_error_le_inverse_power
    n (2*T) bits hn (H^2) (sq_pos_of_pos hH) hN2 hCap2 hb
  simpa only [←pow_mul,show 2*(60*n)=120*n by omega] using h

theorem doubled_matching_for_adoption (p : Parameters) (bits : ℕ)
    (hb : 2*requestedBits p.n p.L ≤ bits) :
    8*(p.n:ℝ)*((2:ℝ)^p.n*(1/2:ℝ)^bits)^((p.n:ℝ)⁻¹) ≤
      eta p*(((2:ℝ)^exponent p.n p.L)⁻¹)^(100*p.n) := by
  let H : ℝ := (2:ℝ)^exponent p.n p.L
  have hH : 0<H := by dsimp [H];positivity
  have hInv : H⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hN := dimension_dyadic_bound p.n p.L (by have:=p.order;omega)
  have h:=matching_error_120 p.n (exponent p.n p.L) bits (by have:=p.order;omega)
    H hH hN le_rfl ((doubled_request_dominates p.n p.L).trans hb)
  have hEta : H⁻¹^(20*p.n) ≤ eta p := by
    calc
      _ ≤ H⁻¹ := by
        simpa only [pow_one] using pow_le_pow_of_le_one (inv_nonneg.mpr (le_of_lt hH)) hInv
          (by have:=p.order;omega : 1 ≤ 20*p.n)
      _ ≤ eta p := eta_dyadic_lower p
  calc
    _ ≤ (H^(120*p.n))⁻¹ := h
    _ = H⁻¹^(20*p.n)*H⁻¹^(100*p.n) := by
      rw [←inv_pow,←pow_add]
      congr 1
      omega
    _ ≤ eta p*H⁻¹^(100*p.n) := mul_le_mul_of_nonneg_right hEta (by positivity)

theorem paper_H_le_request_cap (p : Parameters) :
    H p ≤ (2:ℝ)^exponent p.n p.L := by
  unfold H exponent
  apply pow_le_pow_right₀ (by norm_num)
  have hbase : 256*p.n*p.L ≤ 256*p.n*(p.L+1) :=
    Nat.mul_le_mul_left (256*p.n) (by omega : p.L ≤ p.L+1)
  exact pow_le_pow_left₀ (Nat.zero_le _) hbase 8

theorem doubled_matching_for_paper_adoption (p : Parameters) (bits : ℕ)
    (hb : 2*requestedBits p.n p.L ≤ bits) :
    8*(p.n:ℝ)*((2:ℝ)^p.n*(1/2:ℝ)^bits)^((p.n:ℝ)⁻¹) ≤
      eta p*((H p)⁻¹)^(100*p.n) := by
  have hPaper : 0 < H p := by unfold H;positivity
  have hWide : 0 < (2:ℝ)^exponent p.n p.L := by positivity
  have hInv : ((2:ℝ)^exponent p.n p.L)⁻¹ ≤ (H p)⁻¹ :=
    (inv_le_inv₀ hWide hPaper).2 (paper_H_le_request_cap p)
  exact (doubled_matching_for_adoption p bits hb).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hInv (100*p.n))
      (le_of_lt (eta_positive p)))

end NLARootInitialAdoptionPrecision
end
