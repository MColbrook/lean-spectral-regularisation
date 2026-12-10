module

public import SpectralRegularisation.Implementation.MatrixRecursiveExecutionWork
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace NLAUniformMatrixRuntime

open NLAUniformMatrixRecursiveExecution

/-! Honest cost recurrence for the already proved fixed controller.
The arbitrary-size allocation/padding/cropping wrapper is a separate task. -/

def overheadConstant (q R : ℕ) : ℕ := 2*R*(11*R+300)+300*R*q*q+R+43

theorem radix_square_le_rank_power (q R depth : ℕ) (hRank : q*q ≤ R) :
    (q^depth)*(q^depth) ≤ R^depth := by
  simpa only [mul_pow] using Nat.pow_le_pow_left hRank depth

theorem nodeClock_succ_bound (q R depth : ℕ) (hq : 2 ≤ q) (hRank : q*q ≤ R) :
    nodeClock q R (depth+1) ≤ R*nodeClock q R depth + overheadConstant q R * R^(depth+1) := by
  let n := q^(depth+1)
  let m := q^depth
  have hOrder : n = q*m := by dsimp [n,m]; rw [pow_succ]; ring
  have hPositive : 0 < m := pow_pos (by omega : 0 < q) _
  have hM : m ≤ n*n := by
    have hBase : m ≤ n := by
      have hMul := Nat.mul_le_mul_right m hq
      omega
    have hNPositive : 0 < n := by omega
    have hSquare := Nat.mul_le_mul_left n hNPositive
    nlinarith only [hBase, hSquare]
  have hSize : n*n ≤ R^(depth+1) := radix_square_le_rank_power q R (depth+1) hRank
  have hRPositive : 0 < R := by nlinarith only [hq, hRank]
  have hPower : 1 ≤ R^(depth+1) := Nat.one_le_pow _ _ hRPositive
  let slope := R*(11*R+300)+11
  let constant := R*(11*R+300)+300*R*q*q+R+32
  have hSlope := Nat.mul_le_mul_left slope hSize
  have hConstant := Nat.mul_le_mul_left constant hPower
  change R*(iterationBudget q R n (nodeClock q R depth)+1)+8*n*n+3*m+32 ≤ _
  unfold iterationBudget overheadConstant
  dsimp [slope,constant] at hSlope hConstant
  nlinarith only [hM, hSlope, hConstant]

theorem nodeClock_rank_power_bound (q R depth : ℕ) (hq : 2 ≤ q) (hRank : q*q ≤ R) :
    nodeClock q R depth ≤ (21+depth*overheadConstant q R)*R^depth := by
  induction depth with
  | zero => simp [nodeClock]
  | succ depth ih =>
    have hStep := nodeClock_succ_bound q R depth hq hRank
    have hInduction := Nat.mul_le_mul_left R ih
    calc
      nodeClock q R (depth+1) ≤ R*nodeClock q R depth + overheadConstant q R*R^(depth+1) := hStep
      _ ≤ R*((21+depth*overheadConstant q R)*R^depth) + overheadConstant q R*R^(depth+1) := by omega
      _ = (21+(depth+1)*overheadConstant q R)*R^(depth+1) := by rw [pow_succ]; ring


/-- A fixed strict rank/exponent gap absorbs the linear recursion-depth factor
by elementary Bernoulli; no asymptotic or uniformity witness is assumed. -/
theorem linear_factor_rank_slack (a b r u : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hr : 0 < r) (hGap : r < u) :
    ∃ C > 0, ∀ depth : ℕ, (a+(depth:ℝ)*b)*r^depth ≤ C*u^depth := by
  let v := u/r
  let δ := v-1
  have hv : 1 < v := by dsimp [v]; exact (lt_div_iff₀ hr).2 (by simpa using hGap)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨a+b/δ, by positivity, ?_⟩
  intro depth
  have hBernoulli : 1+(depth:ℝ)*δ ≤ v^depth := by
    simpa only [δ] using one_add_mul_sub_le_pow (by linarith : -1 ≤ v) depth
  have hPower : 1 ≤ v^depth := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hv.le depth
  have hB : (depth:ℝ)*b ≤ (b/δ)*v^depth := by
    calc
      (depth:ℝ)*b = (b/δ)*((depth:ℝ)*δ) := by field_simp
      _ ≤ (b/δ)*v^depth := mul_le_mul_of_nonneg_left (by linarith only [hBernoulli]) (by positivity)
  have hA := mul_le_mul_of_nonneg_left hPower ha.le
  have hCoefficient : a+(depth:ℝ)*b ≤ (a+b/δ)*v^depth := by nlinarith only [hA,hB]
  have hProduct := mul_le_mul_of_nonneg_right hCoefficient (pow_nonneg hr.le depth)
  have hRatio : v^depth*r^depth = u^depth := by
    dsimp [v]
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero depth hr.ne')]
  simpa only [mul_assoc,hRatio] using hProduct

/-- A genuine actual-node clock bound with any strictly larger exponent than
the fixed rational rank. The arbitrary-size wrapper is still charged separately. -/
theorem nodeClock_exponent_bound (q R : ℕ) (ω : ℝ) (hq : 2 ≤ q) (hRank : q*q ≤ R)
    (hGap : (R:ℝ) < (q:ℝ)^ω) :
    ∃ C > 0, ∀ depth : ℕ, (nodeClock q R depth : ℝ) ≤ C*((q:ℝ)^depth)^ω := by
  have hR : (0:ℝ) < R := by
    have hNat : 0 < R := by nlinarith only [hq,hRank]
    exact_mod_cast hNat
  obtain ⟨C,hC,hBound⟩ := linear_factor_rank_slack 21 (overheadConstant q R) R ((q:ℝ)^ω)
    (by norm_num) (Nat.cast_nonneg _) hR hGap
  refine ⟨C,hC,?_⟩
  intro depth
  have hNat := nodeClock_rank_power_bound q R depth hq hRank
  have hReal : (nodeClock q R depth : ℝ) ≤
      (21+(depth:ℝ)*(overheadConstant q R : ℝ))*(R:ℝ)^depth := by exact_mod_cast hNat
  have h := hReal.trans (hBound depth)
  simpa only [Real.rpow_pow_comm (Nat.cast_nonneg q)] using h


/-- A strict finite-rank certificate below a requested exponent supplies a
fixed strictly smaller exponent, leaving slack for all linear depth factors. -/
theorem nodeClock_strict_exponent_bound (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ) < (q:ℝ)^p) :
    ∃ ω < p, ∃ C > 0, ∀ depth : ℕ,
      (nodeClock q R depth : ℝ) ≤ C*((q:ℝ)^depth)^ω := by
  have hqOne : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hqPos : (0:ℝ) < q := by linarith
  have hLog : 0 < Real.log (q:ℝ) := Real.log_pos hqOne
  have hR : (0:ℝ) < R := by
    have hNat : 0 < R := by nlinarith only [hq,hRank]
    exact_mod_cast hNat
  have hLogGap : Real.log (R:ℝ) < p*Real.log (q:ℝ) :=
    (Real.lt_rpow_iff_log_lt hR hqPos).1 hGap
  let L := Real.log (R:ℝ)/Real.log (q:ℝ)
  have hL : L < p := (div_lt_iff₀ hLog).2 hLogGap
  let ω := (L+p)/2
  have hω : ω < p := by dsimp [ω]; linarith
  have hNewGap : (R:ℝ) < (q:ℝ)^ω := by
    apply (Real.lt_rpow_iff_log_lt hR hqPos).2
    apply (div_lt_iff₀ hLog).1
    change L < ω
    dsimp [ω]
    linarith
  obtain ⟨C,hC,hBound⟩ := nodeClock_exponent_bound q R ω hq hRank hNewGap
  exact ⟨ω,hω,C,hC,hBound⟩

end NLAUniformMatrixRuntime

