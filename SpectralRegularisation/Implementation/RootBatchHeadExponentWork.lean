module

public import SpectralRegularisation.Implementation.RootBatchHeadCutoffRateWork
public import SpectralRegularisation.Implementation.RootPhaseParametersMathWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace NLARootBatch.ExactHead
open NLARootPhaseParameters NLAFFTClientBatchedCoreArbitraryLogScale

/-- The integer ceiling used by the machine is bounded before taking
the fast-product fractional power. -/
theorem phase_head_rank_bound (n : ℕ) (n1 : 1≤n) :
    (phaseK n:ℝ)+1≤3*(n:ℝ)^(25/144:ℝ) := by
  let x:ℝ:=(n:ℝ)^(25/144:ℝ)
  have x0:0≤x:=Real.rpow_nonneg (Nat.cast_nonneg n) _
  have x1:1≤x:=Real.one_le_rpow (by exact_mod_cast n1) (by norm_num)
  have xp:x^144=(n:ℝ)^25:=by
    dsimp [x]
    rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have pos:=phaseK_positive n
  have prev:=phaseK_minimal n n1 (phaseK n-1) (by omega)
  have prevReal:((phaseK n-1:ℕ):ℝ)^144<(n:ℝ)^25:=by exact_mod_cast prev
  have below:((phaseK n-1:ℕ):ℝ)<x:=by
    by_contra! high
    have bad:=pow_le_pow_left₀ x0 high 144
    rw [xp] at bad
    exact prevReal.not_ge bad
  have sub:((phaseK n-1:ℕ):ℝ)=(phaseK n:ℝ)-1:=by
    rw [Nat.cast_sub pos]
    norm_num
  rw [sub] at below
  change (phaseK n:ℝ)+1≤3*x
  linarith only [below,x1]

/-- Exact manuscript exponent balance for the observed high-row budget
and the actual integer phase horizon. -/
theorem manuscript_head_rate (n L τ : ℕ) (n1 : 1≤n) (L1 : 1≤L)
    (tauLower : (n:ℝ)^(23/192:ℝ)≤(τ:ℝ)) :
    headCutoffRate n L τ (phaseK n)≤
      1300*logSix n*(L:ℝ)*(n:ℝ)^(1+545/576:ℝ) := by
  have npos:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have nbase:1≤(n:ℝ):=by exact_mod_cast n1
  have Lbase:1≤(L:ℝ):=by exact_mod_cast L1
  have tpos:0<(τ:ℝ):=(Real.rpow_pos_of_pos npos _).trans_le tauLower
  let H:ℝ:=(n:ℝ)^(169/192:ℝ)
  let B:ℝ:=(n:ℝ)^(25/144:ℝ)
  let J:ℝ:=(n:ℝ)^((25/144:ℝ)*(19/50))
  have H0:0≤H:=Real.rpow_nonneg npos.le _
  have B1:1≤B:=Real.one_le_rpow nbase (by norm_num)
  have J1:1≤J:=Real.one_le_rpow nbase (by norm_num)
  have lowerProduct:H*(n:ℝ)^(23/192:ℝ)=(n:ℝ):=by
    dsimp [H]
    rw [←Real.rpow_add npos]
    norm_num
  have divided:(n:ℝ)/(τ:ℝ)≤H:=by
    apply (div_le_iff₀ tpos).mpr
    rw [←lowerProduct]
    exact mul_le_mul_of_nonneg_left tauLower H0
  have rank:(phaseK n:ℝ)+1≤3*B:=phase_head_rank_bound n n1
  have BtoH:B≤H:=Real.rpow_le_rpow_of_exponent_le nbase (by norm_num)
  have first:322*(n:ℝ)*L/(τ:ℝ)+(phaseK n:ℝ)+1≤325*(L:ℝ)*H:=by
    have prec:=mul_le_mul_of_nonneg_left divided (show 0≤322*(L:ℝ) by positivity)
    have eq:322*(n:ℝ)*L/(τ:ℝ)=322*(L:ℝ)*((n:ℝ)/(τ:ℝ)):=by ring
    rw [←eq] at prec
    nlinarith only [prec,rank,BtoH,Lbase,H0]
  have constant:(3:ℝ)^(19/50:ℝ)≤3:=by
    have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3)
      (show (19/50:ℝ)≤1 by norm_num)
    simpa using h
  have powerRank:((phaseK n:ℝ)+1)^(19/50:ℝ)≤3*J:=by
    calc
      _ ≤ (3*B)^(19/50:ℝ):=Real.rpow_le_rpow (by positivity) rank (by norm_num)
      _ = (3:ℝ)^(19/50:ℝ)*J:=by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        dsimp [B,J]
        rw [←Real.rpow_mul npos.le]
      _ ≤ 3*J:=mul_le_mul_of_nonneg_right constant (by positivity)
  have second:1+((phaseK n:ℝ)+1)^(19/50:ℝ)≤4*J:=by
    linarith only [powerRank,J1]
  have logarithm:0≤logSix n:=le_trans (by norm_num) (logSix_ge_one n)
  have price:headCutoffRate n L τ (phaseK n)≤logSix n*(n:ℝ)*(325*(L:ℝ)*H)*(4*J):=by
    unfold headCutoffRate
    exact mul_le_mul (mul_le_mul_of_nonneg_left first (by positivity)) second
      (by positivity) (by positivity)
  apply price.trans_eq
  have exponent:(n:ℝ)*H*J=(n:ℝ)^(1+545/576:ℝ):=by
    dsimp [H,J]
    calc
      _ = ((n:ℝ)^(1:ℝ)*(n:ℝ)^(169/192:ℝ))*
          (n:ℝ)^((25/144:ℝ)*(19/50)):=by rw [Real.rpow_one]
      _ = (n:ℝ)^(1+169/192+(25/144)*(19/50):ℝ):=by
        rw [←Real.rpow_add npos,←Real.rpow_add npos]
      _ = _:=by norm_num
  calc
    _ = 1300*logSix n*(L:ℝ)*((n:ℝ)*H*J):=by ring
    _ = _:=by rw [exponent]
#print axioms phase_head_rank_bound
#print axioms manuscript_head_rate
end NLARootBatch.ExactHead
end
