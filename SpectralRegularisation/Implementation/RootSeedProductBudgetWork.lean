module

public import SpectralRegularisation

@[expose] public section

/-! Exact finite-product error budgets for the seed.
All rational margins are ordinary kernel-checked arithmetic; no exponential
evaluation or native numerical certificate is used. Execution is separate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedProductBudget

def seedEpsilon (n : ℕ) : ℝ := 1/(100*(n:ℝ)^4)

theorem seedEpsilon_nonnegative (n : ℕ) : 0≤seedEpsilon n := by
  unfold seedEpsilon
  positivity

theorem seedEpsilon_positive (n : ℕ) (hn : 1≤n) : 0<seedEpsilon n := by
  have hnr : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  unfold seedEpsilon
  positivity

theorem power_times_linear_le_one (eps : ℝ) (heps : 0≤eps) (k : ℕ) :
    (1+eps)^k*(1-(k:ℝ)*eps)≤1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    calc
      (1+eps)^(k+1)*(1-((k+1:ℕ):ℝ)*eps)=
          (1+eps)^k*(1-(k:ℝ)*eps)-
            (1+eps)^k*(((k:ℝ)+1)*eps^2) := by
        rw [pow_succ]
        push_cast
        ring
      _ ≤ (1+eps)^k*(1-(k:ℝ)*eps) := by
        apply sub_le_self
        positivity
      _ ≤ 1 := ih

theorem power_bound_by_small_total (eps : ℝ) (heps : 0≤eps) (k : ℕ)
    (hSmall : (k:ℝ)*eps≤1/100) : (1+eps)^k≤100/99 := by
  have hd : 0<1-(k:ℝ)*eps := by linarith
  have hp : (1+eps)^k≤1/(1-(k:ℝ)*eps) :=
    (le_div_iff₀ hd).mpr (power_times_linear_le_one eps heps k)
  have hb : 1/(1-(k:ℝ)*eps)≤100/99 := by
    apply (div_le_iff₀ hd).mpr
    linarith
  exact le_trans hp hb

theorem power_bound_near_one (eps tolerance : ℝ) (heps : 0≤eps)
    (ht : 0≤tolerance) (htOne : tolerance≤1) (k : ℕ)
    (hSmall : (k:ℝ)*eps≤tolerance/2) :
    (1+eps)^k≤1+tolerance := by
  have hv : 0≤(k:ℝ)*eps := mul_nonneg (Nat.cast_nonneg k) heps
  have hd : 0<1-(k:ℝ)*eps := by linarith
  have hp : (1+eps)^k≤1/(1-(k:ℝ)*eps) :=
    (le_div_iff₀ hd).mpr (power_times_linear_le_one eps heps k)
  have hm : 0≤((k:ℝ)*eps)*(1-tolerance) :=
    mul_nonneg hv (by linarith)
  have hb : 1/(1-(k:ℝ)*eps)≤1+tolerance := by
    apply (div_le_iff₀ hd).mpr
    nlinarith
  exact le_trans hp hb

theorem seed_total_error (n k : ℕ) (hn : 1≤n) (hk : k≤n*n) :
    (k:ℝ)*seedEpsilon n≤1/100 := by
  have hnr : (1:ℝ)≤n := by exact_mod_cast hn
  have hn2 : (1:ℝ)≤(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
  have hn4 : (n:ℝ)^2≤(n:ℝ)^4 := by
    have h := mul_nonneg (sq_nonneg (n:ℝ)) (show 0≤(n:ℝ)^2-1 by linarith)
    nlinarith
  have hkr0 : (k:ℝ)≤((n*n:ℕ):ℝ) := by exact_mod_cast hk
  have hkr : (k:ℝ)≤(n:ℝ)^2 := by simpa only [Nat.cast_mul,pow_two] using hkr0
  have hd : 0<100*(n:ℝ)^4 := by positivity
  calc
    (k:ℝ)*seedEpsilon n≤(n:ℝ)^2*seedEpsilon n :=
      mul_le_mul_of_nonneg_right hkr (seedEpsilon_nonnegative n)
    _ = (n:ℝ)^2/(100*(n:ℝ)^4) := by unfold seedEpsilon; ring
    _ ≤ 1/100 := (div_le_iff₀ hd).mpr (by nlinarith)

theorem seed_power_bound (n k : ℕ) (hn : 1≤n) (hk : k≤n*n) :
    (1+seedEpsilon n)^k≤100/99 :=
  power_bound_by_small_total _ (seedEpsilon_nonnegative n) k (seed_total_error n k hn hk)

theorem seed_power_below_102 (n k : ℕ) (hn : 1≤n) (hk : k≤n*n) :
    (1+seedEpsilon n)^k<(51:ℝ)/50 :=
  lt_of_le_of_lt (seed_power_bound n k hn hk) (by norm_num)

end NLARootSeedProductBudget
end
