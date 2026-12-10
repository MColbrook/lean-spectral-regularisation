module

public import SpectralRegularisation.Implementation.RootBatchHeadExponentWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.ExactHead
open NLARootPhaseParameters

theorem moment_phase_power_balance (n τ : ℕ) (n1 : 1≤n)
    (tauUpper : (τ:ℝ)≤2*(n:ℝ)^(23/192:ℝ)) :
    (n:ℝ)*((phaseK n:ℝ)+1)^2*((τ:ℝ)+14)^5≤
      9437184*(n:ℝ)^(1+545/576:ℝ) := by
  have nbase:1≤(n:ℝ):=by exact_mod_cast n1
  have npos:0<(n:ℝ):=by positivity
  have X1:1≤(n:ℝ)^(23/192:ℝ):=Real.one_le_rpow nbase (by norm_num)
  have tau:(τ:ℝ)+14≤16*(n:ℝ)^(23/192:ℝ):=by linarith only [tauUpper,X1]
  have rank:=phase_head_rank_bound n n1
  have price:(n:ℝ)*((phaseK n:ℝ)+1)^2*((τ:ℝ)+14)^5≤
      (n:ℝ)*(3*(n:ℝ)^(25/144:ℝ))^2*(16*(n:ℝ)^(23/192:ℝ))^5:=by gcongr
  apply price.trans_eq
  have joined:(n:ℝ)*((n:ℝ)^(25/144:ℝ))^2*((n:ℝ)^(23/192:ℝ))^5=
      (n:ℝ)^(1+545/576:ℝ):=by
    rw [←Real.rpow_mul_natCast npos.le,←Real.rpow_mul_natCast npos.le]
    norm_num only [Nat.cast_ofNat]
    calc
      _ = ((n:ℝ)^(1:ℝ)*(n:ℝ)^((25/144:ℝ)*2))*(n:ℝ)^((23/192:ℝ)*5):=by norm_num [Real.rpow_one]
      _ = (n:ℝ)^(1+(25/144)*2+(23/192)*5:ℝ):=by rw [←Real.rpow_add npos,←Real.rpow_add npos]
      _ = _:=by norm_num
  calc
    _ = 9437184*((n:ℝ)*((n:ℝ)^(25/144:ℝ))^2*((n:ℝ)^(23/192:ℝ))^5):=by ring
    _ = _:=by rw [joined]

theorem cofactor_phase_power_balance (n : ℕ) (n1 : 1≤n) :
    (n:ℝ)*((phaseK n:ℝ)+1)^5≤243*(n:ℝ)^(1+545/576:ℝ) := by
  have nbase:1≤(n:ℝ):=by exact_mod_cast n1
  have npos:0<(n:ℝ):=by positivity
  have rank:=phase_head_rank_bound n n1
  calc
    _ ≤ (n:ℝ)*(3*(n:ℝ)^(25/144:ℝ))^5:=by gcongr
    _ = 243*((n:ℝ)*((n:ℝ)^(25/144:ℝ))^5):=by ring
    _ = 243*(n:ℝ)^(1+(25/144)*5:ℝ):=by
      rw [←Real.rpow_mul_natCast npos.le]
      conv_lhs => arg 2;arg 1;rw [←Real.rpow_one (n:ℝ)]
      rw [←Real.rpow_add npos]
      norm_num
    _ ≤ _:=by gcongr;norm_num
#print axioms moment_phase_power_balance
#print axioms cofactor_phase_power_balance
end NLARootBatch.ExactHead
end
