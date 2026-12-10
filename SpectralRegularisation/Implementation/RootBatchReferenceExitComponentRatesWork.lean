module

public import SpectralRegularisation.Implementation.RootBatchReferenceExitEnvelopePowersWork
public import SpectralRegularisation.Implementation.RootAssemblyActualTrialSharpPriceWork
public import SpectralRegularisation.Implementation.RootBatchScoredRankExitWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace NLARootBatch.Log.Correction
open NLARootGeneralGenerator NLARootPhaseParameters NLARootBatch.ExactHead NLARootBatch.ReferenceTransport
 NLAFFTClientBatchedCoreArbitraryLogScale NLARootLocalStagePotential NLARootTerminalClock
 NLAUniformThinProductRuntime NLARootBatch.ActualTrial

def exitClockScale (p:Parameters):ℝ := exitPhaseSize p.n*(p.L:ℝ)^11

theorem exit_component_rates (p:Parameters) (k r:ℕ)(rank:k≤phaseK p.n)(width:r≤phaseK p.n+1) :
    1≤exitClockScale p ∧ (p.n:ℝ)^2≤exitClockScale p ∧
    adoptionEnvelope p.n r≤4000000*exitClockScale p ∧
    cofactorWeight p.n r≤7776000000*exitClockScale p ∧
    ((p.n+1:ℕ):ℝ)*((k+2:ℕ):ℝ)^2≤1944*exitClockScale p ∧
    ((p.n+1:ℕ):ℝ)^2*(p.L:ℝ)≤4*exitClockScale p ∧
    (k:ℝ)*(30*(p.n:ℝ)+5)≤35*exitClockScale p :=by
  have n1:1≤p.n:=by have:=p.order;omega
  have N:1≤(p.n:ℝ):=by exact_mod_cast n1
  have l1:1≤(p.L:ℝ):=by exact_mod_cast p.level_positive
  have l11:1≤(p.L:ℝ)^11:=one_le_pow₀ l1
  have low:0≤exitPhaseSize p.n:=(sq_nonneg _).trans (exit_phase_powers p.n n1).2.1
  have base:exitPhaseSize p.n≤exitClockScale p:=le_mul_of_one_le_right low l11
  obtain ⟨_,sq,b0,_⟩:=exit_phase_powers p.n n1
  have sqL:=sq.trans base
  have logPrice:logSix p.n*exitPhaseSize p.n≤1000000*exitClockScale p:=by
    calc
      _ ≤ (1000000*(p.L:ℝ)^11)*exitPhaseSize p.n:=mul_le_mul_of_nonneg_right (exit_log_six p) low
      _ = _:=by dsimp only [exitClockScale];ring
  obtain ⟨ad,co⟩:=exit_adoption_cofactor_rates p.n r n1 width
  rw [mul_assoc] at ad co
  have pow: (p.L:ℝ)≤(p.L:ℝ)^11:=by simpa only [pow_one] using (pow_le_pow_right₀ l1 (show 1≤11 by decide))
  have ineq: (p.n:ℝ)+1≤2*(p.n:ℝ):=by linarith
  have K:(k:ℝ)≤(phaseK p.n:ℝ):=by exact_mod_cast rank
  have w:=phase_width_square_work p.n n1
  have W:((p.n+1:ℕ):ℝ)*((k+2:ℕ):ℝ)^2≤1944*exitClockScale p:=by
    push_cast
    calc
      _ ≤ (2*(p.n:ℝ))*((phaseK p.n:ℝ)+2)^2:=by gcongr
      _ = 2*((p.n:ℝ)*((phaseK p.n:ℝ)+2)^2):=by ring
      _ ≤ _:=by linarith only [w,b0,base]
  have area:((p.n+1:ℕ):ℝ)^2*(p.L:ℝ)≤4*exitClockScale p:=by
    push_cast
    calc
      _ ≤ (2*(p.n:ℝ))^2*(p.L:ℝ)^11:=by gcongr
      _ = 4*((p.n:ℝ)^2*(p.L:ℝ)^11):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sq (by positivity)) (by norm_num)
  have kn:(k:ℝ)≤p.n:=by exact_mod_cast rank.trans (phaseK_upper _ n1)
  have sparse:(k:ℝ)*(30*(p.n:ℝ)+5)≤35*exitClockScale p:=by
    calc
      _ ≤ (p.n:ℝ)*(35*(p.n:ℝ)):=by gcongr;linarith
      _ =35*(p.n:ℝ)^2:=by ring
      _ ≤ _:=by gcongr
  exact ⟨(one_le_pow₀ N).trans sqL,sqL,by linarith only [ad,logPrice],by linarith only [co,logPrice],W,area,sparse⟩

theorem exit_scales_le_cubic (p:Parameters): exitClockScale p≤(p.n:ℝ)^3*(p.L:ℝ)^12:=by
  have n1:1≤p.n:=by have:=p.order;omega
  have L:1≤(p.L:ℝ):=by exact_mod_cast p.level_positive
  exact mul_le_mul (exit_phase_powers _ n1).2.2.2 (pow_le_pow_right₀ L (by decide)) (by positivity) (by positivity)

end NLARootBatch.Log.Correction
end
