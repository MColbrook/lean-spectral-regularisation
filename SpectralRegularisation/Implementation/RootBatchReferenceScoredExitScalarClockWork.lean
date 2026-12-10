module

public import SpectralRegularisation.Implementation.RootBatchReferenceExitComponentRatesWork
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


/-- The exit uses the same fixed scheme for the true trial and the stored-log proxy. -/
theorem scored_exit_scalar_clock (q w:ℕ)(hq:2≤q)(hw:q*q≤w)(gap:(w:ℝ)<(q:ℝ)^(119/50:ℝ))(C:ℝ)(extra:ℕ):
    ∃ Z:ℝ,0<Z ∧ ∀ (p:Parameters)(k r l t v u:ℕ),
    k≤phaseK p.n → l≤p.n → r≤k+1 → l≤k+1 →
    t≤trialClock q w p.n r l →
    v≤NLAUniformThinProductRoot.rootClock q w p.n k+18*(p.n*p.n)+k*(30*p.n+5)+52 →
    (u:ℝ)≤100+(18*p.n*p.n:ℕ)+C*(adoptionEnvelope p.n (max r l)+cofactorWeight p.n (max r l))+
       (if k<phaseK p.n then 0 else (3000400*(p.n+1)^2*p.L:ℕ):ℝ) →
    (((t+1+v)+1+u+extra:ℕ):ℝ)≤Z*exitClockScale p :=by
  obtain ⟨ω,KT,two,below,KT0,trial⟩:=paper_trial_price q w (119/50) hq hw gap
  obtain ⟨ωp,twoP,belowP,KP,KP0,proxy⟩:=rootClock_strict_exponent q w (119/50) hq hw gap
  let Z:=12000000*(KT+KP)+8000000000*(abs C)+(extra:ℝ)+20000000
  refine ⟨Z,by dsimp only [Z];positivity,?_⟩
  intro p k r l t v u K ln rk lk tbound vbound ubound
  let B:=exitClockScale p
  let n:=p.n
  have n1:1≤p.n:=by have:=p.order;omega
  have kn:k≤p.n:=K.trans (phaseK_upper _ n1)
  have maxK:max r l≤phaseK p.n+1:=max_le (by omega) (by omega)
  obtain ⟨one,sq,ad,co,wid,look,sp⟩:=exit_component_rates p k (max r l) K maxK
  obtain ⟨_,_,aK,_,_,_,_⟩:=exit_component_rates p k (phaseK p.n) K (by omega)
  have thinT:=skinny_envelope_bound p.n (phaseK p.n) (k+1) n1 (by omega) two below.le
  have thinP:=skinny_envelope_bound p.n (phaseK p.n) k n1 (by omega) twoP belowP.le
  have trialWork:=trial p.n r l k ln rk lk
  have rootWork:=proxy p.n k (by have:=le_max_right 1 p.n;omega)
  have trialPrice:(t:ℝ)≤(12000000*KT+18+466560)*B:=by
    have paid:(t:ℝ)≤trialClock q w p.n r l:=by exact_mod_cast tbound
    have power:sizeWeight p.n (k+1) ω≤12000000*B:=by dsimp only [B];linarith only [thinT,aK]
    have Kp:=mul_le_mul_of_nonneg_left power KT0.le
    change _≤_*exitClockScale p
    nlinarith only [paid,trialWork,Kp,sq,wid]
  have proxyPrice:(v:ℝ)≤(12000000*KP+18+35+52)*B:=by
    have paid:(v:ℝ)≤(NLAUniformThinProductRoot.rootClock q w p.n k:ℝ)+18*((p.n:ℝ)*(p.n:ℝ))+(k:ℝ)*(30*(p.n:ℝ)+5)+52:=by exact_mod_cast vbound
    have power:sizeWeight p.n k ωp≤12000000*B:=by dsimp only [B];linarith only [thinP,aK]
    have Kp:=mul_le_mul_of_nonneg_left power KP0.le
    change _≤_*exitClockScale p
    nlinarith only [paid,rootWork,Kp,sq,sp,one]
  have log0:0≤logSix p.n:=(by norm_num:(0:ℝ)≤1).trans (logSix_ge_one _)
  have env0:0≤adoptionEnvelope p.n (max r l)+cofactorWeight p.n (max r l):=by
    unfold adoptionEnvelope cofactorWeight
    positivity
  have charge:C*(adoptionEnvelope p.n (max r l)+cofactorWeight p.n (max r l))≤8000000000*(abs C)*B:=by
    have cabs:=mul_le_mul_of_nonneg_right (le_abs_self C) env0
    have total:adoptionEnvelope p.n (max r l)+cofactorWeight p.n (max r l)≤8000000000*B:=by
      dsimp only [B];linarith only [ad,co,one]
    have pos:=mul_le_mul_of_nonneg_left total (abs_nonneg C)
    nlinarith only [cabs,pos]
  have switch:(if k<phaseK p.n then 0 else (3000400*(p.n+1)^2*p.L:ℕ):ℝ)≤12001600*B:=by
    split_ifs
    · dsimp [B];linarith only [one]
    · push_cast
      push_cast at look
      dsimp only [B]
      nlinarith only [look]
  have U:(u:ℝ)≤(100+18+8000000000*(abs C)+12001600)*B:=by
    push_cast at ubound
    push_cast at switch
    dsimp only [B] at charge switch ⊢
    nlinarith only [ubound,charge,switch,one,sq]
  have extraPaid:(extra:ℝ)≤(extra:ℝ)*B:=le_mul_of_one_le_right (by positivity) one
  change _≤Z*B
  push_cast
  dsimp only [Z]
  nlinarith only [trialPrice,proxyPrice,U,extraPaid,(show 1≤B from one)]

end NLARootBatch.Log.Correction
end
