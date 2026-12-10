module

public import SpectralRegularisation.Implementation.RootBatchHeadExponentWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.ExactHead
open NLARootPhaseParameters

theorem phase_horizon_lower_real (n : ℕ) (n1 : 1≤n) :
    (n:ℝ)^(25/144:ℝ)≤(phaseK n:ℝ) := by
  let x:ℝ:=(n:ℝ)^(25/144:ℝ)
  have xp:x^144=(n:ℝ)^25:=by
    dsimp [x]
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have feasible:(n:ℝ)^25≤(phaseK n:ℝ)^144:=by exact_mod_cast phaseK_feasible n
  change x≤_
  by_contra! bad
  have strict:=pow_lt_pow_left₀ bad (Nat.cast_nonneg (phaseK n)) (by decide : 144≠0)
  rw [xp] at strict
  exact strict.not_ge feasible

/-- The one-time quadratic reference preparation is divided by the
actual positive integer horizon, with both ceiling errors retained. -/
theorem reference_setup_phase_balance (n τ : ℕ) (n1 : 1≤n)
    (tauUpper : (τ:ℝ)≤2*(n:ℝ)^(23/192:ℝ)) :
    (n:ℝ)^2*((τ:ℝ)+14)/(phaseK n:ℝ)≤16*(n:ℝ)^(1+545/576:ℝ) := by
  have nbase:1≤(n:ℝ):=by exact_mod_cast n1
  have npos:0<(n:ℝ):=by positivity
  have Kpos:0<(phaseK n:ℝ):=by exact_mod_cast (show 0<phaseK n by have:=phaseK_positive n;omega)
  have X1:1≤(n:ℝ)^(23/192:ℝ):=Real.one_le_rpow nbase (by norm_num)
  have tau:(τ:ℝ)+14≤16*(n:ℝ)^(23/192:ℝ):=by linarith only [tauUpper,X1]
  have horizon:=phase_horizon_lower_real n n1
  have power:(n:ℝ)^2*(n:ℝ)^(23/192:ℝ)=
      (n:ℝ)^(1+545/576:ℝ)*(n:ℝ)^(25/144:ℝ):=by
    rw [←Real.rpow_natCast,←Real.rpow_add npos,←Real.rpow_add npos]
    norm_num
  apply (div_le_iff₀ Kpos).mpr
  calc
    _ ≤ (n:ℝ)^2*(16*(n:ℝ)^(23/192:ℝ)):=by gcongr
    _ = 16*((n:ℝ)^2*(n:ℝ)^(23/192:ℝ)):=by ring
    _ = 16*((n:ℝ)^(1+545/576:ℝ)*(n:ℝ)^(25/144:ℝ)):=by rw [power]
    _ = (16*(n:ℝ)^(1+545/576:ℝ))*(n:ℝ)^(25/144:ℝ):=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_left horizon (by positivity)
#print axioms phase_horizon_lower_real
#print axioms reference_setup_phase_balance
end NLARootBatch.ExactHead
end
