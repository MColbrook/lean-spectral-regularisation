module

public import SpectralRegularisation.Implementation.RootAssemblyActualTrialCoordinatesWork
public import SpectralRegularisation.Implementation.RootAssemblyActualTrialBasisWork
public import SpectralRegularisation.Implementation.RootAssemblyActualTrialFinishWork
public import SpectralRegularisation.Implementation.RootAssemblyActualTrialFastPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1900000
namespace NLARootBatch.ActualTrial
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAResolventTrueVectors
  NLAFFTClientCauchyDenseCanonicalData NLARootBatch.FactoredPerturbation
def materializeTrial {q w : ℕ} (sch:NLAFixedRankMatrix.Scheme q w):=
  sequenceProgram formCoordinates (sequenceProgram (basisFactors sch) (finishTrial sch))
/-- The matrix emitted on the current accepted log is the true trial point, before
the subsequent correction. All packed products and the addition are executed. -/
theorem materialize_trial {q w n r l:ℕ} (sch:NLAFixedRankMatrix.Scheme q w) (hq:2≤q)
    {D:SourceData n r l} (a:MachineState) (pc:a.pc=0) (data:OrdinarySource D a) :
    ∃ t f,execute (materializeTrial sch) t a=some f ∧ Halted (materializeTrial sch) f ∧
      t≤trialClock q w n r l ∧ f.indices 193006=adjointEnd (a.indices 31+2*n*l) n l+4*(n*l)+2*(n*n) ∧
      f.indices 31=f.indices 193006+2*(n*n) ∧ StoredMatrix D.B 193006 f ∧
      (∀ z, z < a.indices 31 → f.memory z=a.memory z) ∧
      (∀ i, guardedTrialIndex i=true → f.indices i=a.indices i) ∧
      ∀ (i : ℕ), 90000 ≤ i → f.registers i=a.registers i := by
  obtain ⟨u,b,go,hb,uc,bt,mid,qf,sh,mb,ib,rb⟩:=form_coordinates a pc data
  let c:MachineState:={b with pc:=0}
  have d1:OrdinarySource D c:=mid.transfer (fun i _=>rfl) le_rfl (fun z _=>rfl)
  have q1:StoredMatrix (D.Q*D.F) 184205 c:=stored_matrix_transfer qf rfl le_rfl (fun z _=>rfl)
  have s1:StoredMatrix D.Sᴴ 184103 c:=stored_matrix_transfer sh rfl le_rfl (fun z _=>rfl)
  obtain ⟨v,g,ge,hg,vc,gt,dat,L,R,mg,ig,rg⟩:=basis_factors sch hq c rfl d1 q1 s1
  let h:MachineState:={g with pc:=0}
  have d2:OrdinarySource D h:=dat.transfer (fun i _=>rfl) le_rfl (fun z _=>rfl)
  have Le:StoredMatrix (D.X₀*(D.Q*D.F)) 193003 h:=stored_matrix_transfer L rfl le_rfl (fun z _=>rfl)
  have Ri:StoredMatrix (D.Sᴴ*D.W₀) 193004 h:=stored_matrix_transfer R rfl le_rfl (fun z _=>rfl)
  obtain ⟨j,f,fe,hf,jc,addr,front,val,mf,ix,rf⟩:=finish_trial sch hq h rfl d2 Le Ri
  have inner:=execute_sequence _ _ _ _ _ _ _ ge hg fe
  have stop:=halted_sequence (basisFactors sch) (finishTrial sch) f hf
  let final:=relocateState formCoordinates.length (relocateState (basisFactors sch).length f)
  change g.indices 31=b.indices 31+4*(n*l) at gt
  change f.indices 193006=g.indices 31+2*(n*n) at addr
  change f.indices 31=g.indices 31+4*(n*n) at front
  have bGrow:a.indices 31≤b.indices 31:=by rw [bt];unfold adjointEnd adjointDest;omega
  have gGrow:b.indices 31≤g.indices 31:=by omega
  refine ⟨_,final,execute_sequence _ _ _ _ _ _ _ go hb inner,halted_sequence _ _ _ stop,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold trialClock trialFastClock;omega
  · change f.indices 193006=_;rw [addr,gt,bt]
  · change f.indices 31=f.indices 193006+2*(n*n);omega
  · exact stored_matrix_transfer val rfl le_rfl (fun z _=>rfl)
  · intro z hz
    exact (mf z (hz.trans_le (bGrow.trans gGrow))).trans ((mg z (hz.trans_le bGrow)).trans (mb z hz))
  · intro i keep
    have src:=keep
    simp [guardedTrialIndex] at src
    exact (ix i (by omega) (by simp;omega)).trans ((ig i (by omega) (by simp;omega)).trans (ib i keep))
  · intro i hi;exact (rf i (by omega)).trans ((rg i (by omega)).trans (rb i hi))
end NLARootBatch.ActualTrial
end
