module

public import SpectralRegularisation.Implementation.RootBatchOriginalTrialAndExitStateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace NLARootBatch.Log.Correction
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Pairing NLARootBatch.ExactHead
  NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather NLARootBatch.ReferenceTransport NLARootIndividualReference
  NLARootLocalStagePotential NLAFFTClientCauchyDenseCanonicalData NLARootBatch.ActualTrial NLARootBatch.FactoredPerturbation
  NLARootBatch.Log.Nominal NLARootBatch.Log.Pack NLAMatrixMemoryRefinement NLAUniformThinProductRoot
open scoped Matrix.Norms.L2Operator
def physicalExitMatrices {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w):Program:=sequenceProgram (materializeTrial sch) (materializeProxy sch)
structure ExitMatrices {p:Parameters}{r l:ℕ}(D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)(lv:Fin p.n→ℕ)
    (R:Bool→CMatrix p.n)(d F G:ℕ)(score:Fin p.n→ℝ)(flags:Finset (Fin p.n))(E:CMatrix p.n)(f:MachineState):Prop where
  head:HeadMemory D z pick lv R d F G f
  call:CallSource D z f
  scores:FrozenMeasuredScores (p:=p) D score flags f
  actual:StoredMatrix D.B 193006 f
  nominal:StoredMatrix E 187736 f
  level:f.indices 91010=p.L
  radius:f.registers 106180=p.radius
  delta:f.registers 90000=p.delta
theorem logged_exit_matrices {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {p:Parameters}{r l d F G k bank:ℕ}{D:SourceData p.n r l}{z:Fin p.n→ℂ}{pick:Selected D z}{lv:Fin p.n→ℕ}{R:Bool→CMatrix p.n}
    (a:MachineState)(pc:a.pc=0)(src:ExitSource (p:=p) D z pick lv R d F G k bank a)(ref:StoredMatrix (D.X₀*diagonal D.eigenvals*D.W₀) 120001 a)
    {score:Fin p.n→ℝ}{flags:Finset (Fin p.n)}(scores:FrozenMeasuredScores (p:=p) D score flags a):
    ∃ t u f, execute (physicalExitMatrices sch) (t+1+u) a=some f ∧ Halted (physicalExitMatrices sch) f ∧
      t≤trialClock q w p.n r l ∧ u≤rootClock q w p.n k+18*(p.n*p.n)+k*(30*p.n+5)+52 ∧
      ExitMatrices (p:=p) D z pick lv R d F G score flags (proxyMatrix (physicalE p.n a) (recordBase p.n bank 1) k a.memory) f ∧
      f.indices 31=adjointEnd (a.indices 31+2*p.n*l) p.n l+4*(p.n*l)+8*(p.n*p.n)+4*(p.n*k):=by
  obtain ⟨t,b,ex,hb,paid,ready,B,sc,prior,front⟩:=original_trial_and_exit_data sch hq a pc src ref scores
  let c:MachineState:={b with pc:=0}
  obtain ⟨u,f,ef,hf,cost,slot,top,value,mem,ix,re⟩:=materialize_recorded_proxy sch hq c rfl ready.dimension ready.count ready.bankAddress ready.records ready.proxySpan
  have grow:b.indices 31≤f.indices 31:=by change f.indices 187736=b.indices 31+4*(p.n*k)+2*(p.n*p.n) at slot;omega
  have keep(i:ℕ)(h:i∈callSourcePorts):f.indices i=b.indices i:=by
    simp only [callSourcePorts,List.mem_cons,List.not_mem_nil,or_false] at h;apply ix <;> omega
  have hk(i:ℕ)(h:i∈sharedHeadPorts):f.indices i=b.indices i:=by
    simp only [sharedHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at h;apply ix <;> omega
  let last:=relocateState (materializeTrial sch).length f
  have nom:StoredMatrix (proxyMatrix (physicalE p.n a) (recordBase p.n bank 1) k a.memory) 187736 last:=
    ⟨by change f.indices 187736+2*p.n*p.n≤f.indices 31;simpa only [Nat.mul_assoc] using top.ge,
    by change rawMatrix f.memory (f.indices 187736) p.n p.n=_;rw [←square_raw_matrix];exact value.trans prior⟩
  have done:ExitMatrices (p:=p) D z pick lv R d F G score flags _ last:=
    ⟨ready.head.move grow mem hk,ready.call.move keep grow mem,
      sc.after_prefix grow mem (ix _ (by decide) (by decide)) (ix _ (by decide) (by decide)) (ix _ (by decide) (by decide)) (re _ (by decide) (by decide)),
      stored_matrix_transfer B (ix _ (by decide) (by decide)) grow mem,nom,(ix _ (by decide) (by decide)).trans ready.level,
      (re _ (by decide) (by decide)).trans ready.radius,(re _ (by decide) (by decide)).trans ready.delta⟩
  refine ⟨t,u,last,execute_sequence (materializeTrial sch) (materializeProxy sch) a b f t u ex hb ef,halted_sequence _ _ _ hf,paid,cost,done,?_⟩
  change f.indices 31=_;change f.indices 187736=b.indices 31+4*(p.n*k)+2*(p.n*p.n) at slot;omega
end NLARootBatch.Log.Correction
end
