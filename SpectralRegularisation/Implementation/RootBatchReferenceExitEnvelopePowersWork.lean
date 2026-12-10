module

public import SpectralRegularisation.Implementation.RootBatchSetupExponentBalanceWork
public import SpectralRegularisation.Implementation.RootBatchAcceptedPanelPhaseClockWork
public import SpectralRegularisation.Implementation.RootGeneralCofactorEnvelopeWork
public import SpectralRegularisation.Implementation.RootTerminalStaticFactorsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootBatch.Log.Correction
open NLARootGeneralGenerator NLARootPhaseParameters NLARootBatch.ExactHead NLARootBatch.ReferenceTransport
 NLAFFTClientBatchedCoreArbitraryLogScale NLARootLocalStagePotential NLARootTerminalClock

def exitPhaseSize (n:ℕ):ℝ := (phaseK n:ℝ)*(n:ℝ)^(1+545/576:ℝ)

theorem exit_phase_powers (n:ℕ)(n1:1≤n) :
    (n:ℝ)^2*(n:ℝ)^((25/144:ℝ)*(19/50))≤exitPhaseSize n ∧
    (n:ℝ)^2≤exitPhaseSize n ∧ (n:ℝ)^(1+545/576:ℝ)≤exitPhaseSize n ∧ exitPhaseSize n≤(n:ℝ)^3 :=by
  have N:1≤(n:ℝ):=by exact_mod_cast n1
  have N0:0<(n:ℝ):=by positivity
  have K:1≤(phaseK n:ℝ):=by exact_mod_cast phaseK_positive n
  have J:1≤(n:ℝ)^((25/144:ℝ)*(19/50)):=Real.one_le_rpow N (by norm_num)
  have hi:=phase_horizon_lower_real n n1
  have lo:(n:ℝ)^2*(n:ℝ)^((25/144:ℝ)*(19/50))≤exitPhaseSize n:=by
    calc
      _ = (n:ℝ)^(2+(25/144)*(19/50):ℝ):=by rw [←Real.rpow_natCast,←Real.rpow_add N0];norm_num
      _ ≤ (n:ℝ)^(25/144+(1+545/576):ℝ):=Real.rpow_le_rpow_of_exponent_le N (by norm_num)
      _ = (n:ℝ)^(25/144:ℝ)*(n:ℝ)^(1+545/576:ℝ):=Real.rpow_add N0 _ _
      _ ≤ _:=mul_le_mul_of_nonneg_right hi (by positivity)
  have sz:(n:ℝ)^2≤exitPhaseSize n:=(le_mul_of_one_le_right (sq_nonneg _) J).trans lo
  have cap:(phaseK n:ℝ)≤n:=by exact_mod_cast phaseK_upper n n1
  have qpow:(n:ℝ)^(1+545/576:ℝ)≤(n:ℝ)^2:=by
    simpa only [Real.rpow_two] using (Real.rpow_le_rpow_of_exponent_le N (show (1+545/576:ℝ)≤2 by norm_num))
  refine ⟨lo,sz,?_,?_⟩
  · exact le_mul_of_one_le_left (by positivity) K
  · calc
      _ ≤ (n:ℝ)*(n:ℝ)^2:=mul_le_mul cap qpow (by positivity) (by positivity)
      _ = _:=by ring

theorem exit_adoption_cofactor_rates (n r:ℕ)(n1:1≤n)(width:r≤phaseK n+1):
    adoptionEnvelope n r≤4*logSix n*exitPhaseSize n ∧ cofactorWeight n r≤7776*logSix n*exitPhaseSize n :=by
  let B:ℝ:=(n:ℝ)^(25/144:ℝ)
  let J:ℝ:=(n:ℝ)^((25/144:ℝ)*(19/50))
  have N:1≤(n:ℝ):=by exact_mod_cast n1
  have B0:0≤B:=by dsimp [B];positivity
  have J1:1≤J:=Real.one_le_rpow N (by norm_num)
  have above:((max 1 r:ℕ):ℝ)≤3*B:=by
    have le0:max 1 r≤phaseK n+1:=max_le (by omega) width
    exact (by exact_mod_cast le0 : ((max 1 r:ℕ):ℝ)≤((phaseK n+1:ℕ):ℝ)).trans (by simpa using phase_head_rank_bound n n1)
  have h3:(3:ℝ)^(19/50:ℝ)≤3:=by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤3) (show (19/50:ℝ)≤1 by norm_num)
  have pow:((max 1 r:ℕ):ℝ)^(19/50:ℝ)≤3*J:=by
    calc
      _ ≤ (3*B)^(19/50:ℝ):=Real.rpow_le_rpow (by positivity) above (by norm_num)
      _ = (3:ℝ)^(19/50:ℝ)*J:=by rw [Real.mul_rpow (by norm_num) B0];unfold B J;rw [←Real.rpow_mul (Nat.cast_nonneg n)]
      _ ≤ _:=mul_le_mul_of_nonneg_right h3 (by positivity)
  have lg:0≤logSix n:=(by norm_num:(0:ℝ)≤1).trans (logSix_ge_one n)
  obtain ⟨base,_,powLo,_⟩:=exit_phase_powers n n1
  have cap:(r:ℝ)+1≤2*((phaseK n:ℝ)+1):=by exact_mod_cast (show r+1≤2*(phaseK n+1) by omega)
  have cof:(n:ℝ)*((r:ℝ)+1)^5≤7776*exitPhaseSize n:=by
    have bound:=cofactor_phase_power_balance n n1
    calc
      _ ≤ (n:ℝ)*(2*((phaseK n:ℝ)+1))^5:=by gcongr
      _ =32*((n:ℝ)*((phaseK n:ℝ)+1)^5):=by ring
      _ ≤ _:=by linarith only [bound,powLo]
  constructor
  · have one:1+((max 1 r:ℕ):ℝ)^(19/50:ℝ)≤4*J:=by linarith
    calc
      _ ≤ logSix n*(n:ℝ)^2*(4*J):=mul_le_mul_of_nonneg_left one (by positivity)
      _ = 4*logSix n*((n:ℝ)^2*J):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left base (by positivity)
  · unfold cofactorWeight
    calc
      _ = logSix n*((n:ℝ)*((r:ℝ)+1)^5):=by ring
      _ ≤ logSix n*(7776*exitPhaseSize n):=mul_le_mul_of_nonneg_left cof lg
      _ = _:=by ring

theorem exit_log_six (p:Parameters): logSix p.n ≤ 1000000*(p.L:ℝ)^11 :=by
  have size:((NLAFFTClientScalarLogBounds.logSize (p.n+2):ℕ):ℝ)≤10*(p.L:ℝ):=by exact_mod_cast terminal_log_size p
  have L:1≤(p.L:ℝ):=by exact_mod_cast p.level_positive
  calc
    _ ≤ (10*(p.L:ℝ))^6:=by unfold logSix;gcongr
    _ = 1000000*(p.L:ℝ)^6:=by ring
    _ ≤ _:=by gcongr <;> norm_num

end NLARootBatch.Log.Correction
end
