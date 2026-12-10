module

public import SpectralRegularisation.Implementation.RootAssemblyUniformOrdinarySeedWork
public import SpectralRegularisation.Implementation.RootIndividualCompactedStretchUniformClockWork
public import SpectralRegularisation.Implementation.RootIndividualRoundClassifiedStretchWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
namespace NLARootDepthZero
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootRecurrentSelector NLARootTerminalContinuation NLARootGeneralGenerator NLAExternalUniformMatrixBackend
  NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence NLARootCubicMainLogRate
  NLARootGlobalExponentBudget

theorem compacted_rescan_price {p:Parameters} {u v:ℕ} {C:ℝ} (hc:0≤C)
    (stretch:(u:ℝ)≤C*(p.n:ℝ)^3*(p.L:ℝ)^12) (scan:v≤3000000*(p.n+1)^2*p.L):
    ((u+1+v:ℕ):ℝ)≤mainLogCoefficient (C+3000001) 12*(p.n:ℝ)^3*(Real.log ((p.n:ℝ)/p.delta))^12:=by
  have lv:(1:ℝ)≤p.L:=by exact_mod_cast p.level_positive
  have n1:(1:ℝ)≤(p.n:ℝ)+1:=by linarith only [show (0:ℝ)≤p.n by positivity]
  let B:=((p.n:ℝ)+1)^3*(p.L:ℝ)^12
  have bu:(u:ℝ)≤C*B:=stretch.trans (by dsimp [B];rw [←mul_assoc];gcongr <;> linarith)
  have hscan:(v:ℝ)≤3000000*((p.n:ℝ)+1)^2*(p.L:ℝ):=by exact_mod_cast scan
  have nscale:((p.n:ℝ)+1)^2≤((p.n:ℝ)+1)^3:=pow_le_pow_right₀ n1 (by decide)
  have lscale:(p.L:ℝ)≤(p.L:ℝ)^12:=by simpa only [pow_one] using pow_le_pow_right₀ lv (by decide:1≤12)
  have bv:(v:ℝ)≤3000000*B:=hscan.trans (by dsimp [B];rw [←mul_assoc];gcongr)
  have unit:1≤B:=by dsimp [B];exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ n1) (one_le_pow₀ lv)
  have total:((u+1+v:ℕ):ℝ)≤(C+3000001)*B:=by push_cast;linarith only [bu,bv,unit]
  apply total.trans (le_trans ?_ (cubic_log_conversion (C+3000001) 12 p.n p.delta (by linarith) p.order p.delta_positive (by linarith only [p.delta_half])))
  dsimp [B];rw [←mul_assoc];gcongr
  exact actual_parameter_level p

def compactedScan {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (be:UniformBackend):Program:=
  sequenceProgram (compactedIndividualStretch sch be) secondSelector

theorem compacted_scan_return {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C) {p:Parameters} {A base:CMatrix p.n} {j:ℕ} {start:MachineState}
    (acc:accelerated p) (stored:StoredRound p A base j start) (controls:RoundControls p start):
    ∃ (u k v:ℕ) (b r s:MachineState),IndividualCheckpoint p A base k b ∧
      execute secondSelector v {b with pc:=0}=some s ∧ Halted secondSelector s ∧ RoundObservation p A base k b r s ∧
      let code:=compactedScan sch be
      let f:=relocateState (compactedIndividualStretch sch be).length s
      execute code (u+1+v) {start with pc:=0}=some f ∧ Halted code f ∧
      ((s.indices 114016=0 ∧ s.indices 114013≤paperM p.n p.depth) ∨
       (s.indices 114016=2 ∧ paperM p.n p.depth<s.indices 114013 ∧ totalWeight r<p.n)) ∧
      j≤k ∧ k-j<200*p.n*p.L ∧
      ((u+1+v:ℕ):ℝ)≤mainLogCoefficient (individualStretchCoefficient q R be C+3000001) 12*(p.n:ℝ)^3*(Real.log ((p.n:ℝ)/p.delta))^12:=by
  obtain ⟨u,k,b,est,hs,cp,layout,stop,lo,ct,price⟩:=compacted_stretch_uniform_clock sch hq be adopt acc stored controls
  obtain ⟨v,r,s,ev,hv,obs,cv⟩:=stored_scan_cost cp.stored cp.controls
  have nonind:s.indices 114016≠1:=(checkpoint_flag cp obs) ▸ stop
  have kind:(s.indices 114016=0 ∧ s.indices 114013≤paperM p.n p.depth) ∨
      (s.indices 114016=2 ∧ paperM p.n p.depth<s.indices 114013 ∧ totalWeight r<p.n):=by
    rcases classified_individual_exit obs acc nonind with ⟨flag,cap,_,_,_⟩|batch
    · exact Or.inl ⟨flag,cap⟩
    · exact Or.inr batch
  have ex:=execute_sequence (compactedIndividualStretch sch be) secondSelector {start with pc:=0} b s u v est hs ev
  exact ⟨u,k,v,b,r,s,cp,ev,hv,obs,ex,halted_sequence _ _ _ hv,kind,lo,ct,
    compacted_rescan_price (individual_stretch_coefficient_positive q R be C).le price cv⟩
end NLARootDepthZero
end
