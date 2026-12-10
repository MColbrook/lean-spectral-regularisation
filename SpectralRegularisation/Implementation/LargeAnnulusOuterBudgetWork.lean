module

public import SpectralRegularisation.Implementation.LargeAnnulusOuterInitializationWork

@[expose] public section

/-! Kernel-checked integer/real bounds for the executed finite outer loop.
Powers and logarithms here specify proof bounds. The runtime budget itself
was computed by the charged ceil-log program in the initialization theorem. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusOuterBudget
open NLALargeAnnulusOuterInitialization

def roundOverhead (n : ℕ) : ℕ := 2*(Nat.clog 2 n*(36*n+7))+29*n+101

theorem budget_pos (n : ℕ) : 0 < budget n := by unfold budget;omega

theorem budget_power_strict (n : ℕ) : n < 2^(budget n) := by
  have hBound : n ≤ 2^(Nat.clog 2 n) := Nat.le_pow_clog (by decide : 1 < (2:ℕ)) n
  have hPos : 0 < (2:ℕ)^(Nat.clog 2 n) := by positivity
  unfold budget
  rw [pow_succ]
  omega

theorem clog_mono_of_le (n N : ℕ) (h : n ≤ N) : Nat.clog 2 n ≤ Nat.clog 2 N :=
  NLANaturalCeilLog.clog_le_of_le_power n (Nat.clog 2 N)
    (h.trans (Nat.le_pow_clog (by decide : 1 < (2:ℕ)) N))

theorem roundOverhead_mono (n N : ℕ) (h : n ≤ N) : roundOverhead n ≤ roundOverhead N := by
  have hc:=clog_mono_of_le n N h
  have hLinear : 36*n+7 ≤ 36*N+7 := by omega
  have hProduct:=Nat.mul_le_mul hc hLinear
  unfold roundOverhead
  omega

theorem size_bound_step (N used oldCount nextCount : ℕ)
    (hBound : 2^used*oldCount ≤ N) (hHalf : nextCount ≤ oldCount/2) :
    2^(used+1)*nextCount ≤ N := by
  have hDouble : 2*nextCount ≤ oldCount := by omega
  calc
    2^(used+1)*nextCount=2^used*(2*nextCount) := by ring
    _ ≤ 2^used*oldCount := Nat.mul_le_mul_left _ hDouble
    _ ≤ N := hBound

theorem retained_label_prevents_exhaustion (N used count : ℕ)
    (hUsed : used=budget N) (hPos : 0 < count) (hSize : 2^used*count ≤ N) : False := by
  have hPow : 2^used ≤ 2^used*count := by
    simpa using Nat.mul_le_mul_left (2^used) (show 1 ≤ count by omega)
  have hStrict:=budget_power_strict N
  rw [←hUsed] at hStrict
  omega

theorem frontier_step (N remaining count frontier arena : ℕ)
    (hCount : count ≤ N) (hRemaining : 0 < remaining)
    (hFront : frontier+4*N*remaining ≤ arena) :
    frontier+4*count+4*N*(remaining-1) ≤ arena := by
  have hCount4 : 4*count ≤ 4*N := Nat.mul_le_mul_left 4 hCount
  have hSplit : 4*N*remaining=4*N*(remaining-1)+4*N := by
    calc
      4*N*remaining=4*N*((remaining-1)+1) := by congr 1;omega
      _=4*N*(remaining-1)+4*N := by ring
  omega

theorem current_arena_fits (N remaining count frontier arena : ℕ)
    (hCount : count ≤ N) (hRemaining : 0 < remaining)
    (hFront : frontier+4*N*remaining ≤ arena) : frontier+4*count ≤ arena := by
  have h:=frontier_step N remaining count frontier arena hCount hRemaining hFront
  omega

theorem derivative_parameters (m : ℕ) (hm : 200 < m) :
    m ≤ 2*NLARootSplitNumerics.derivativeOrder m ∧
    NLARootSplitNumerics.derivativeOrder m < m ∧
    2*(m-NLARootSplitNumerics.derivativeOrder m)+2 ≤ m+3 := by
  unfold NLARootSplitNumerics.derivativeOrder
  omega

theorem derivative_scale (m : ℕ) (hm : 200 < m) :
    (2:ℝ)*(m-NLARootSplitNumerics.derivativeOrder m : ℕ)+2 ≤ (m+3 : ℕ) := by
  exact_mod_cast (derivative_parameters m hm).2.2

theorem threshold_pos (B : ℕ) : 0 < NLARootRadiusEndpoints.threshold B := by
  unfold NLARootRadiusEndpoints.threshold
  positivity

theorem approximation_radius_pos (m B : ℕ) :
    0 < NLARootRadiusEndpoints.threshold B/(100*((m+3 : ℕ):ℝ)) := by
  have h:=threshold_pos B
  positivity

end NLALargeAnnulusOuterBudget
end
