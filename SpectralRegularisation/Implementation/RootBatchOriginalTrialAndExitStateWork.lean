module

public import SpectralRegularisation.Implementation.RootBatchMeasuredProxyCorrectionStateWork
public import SpectralRegularisation.Implementation.RootAssemblyMaterializedTrialWork
public import SpectralRegularisation.Implementation.RootAssemblyActualTrialFromHeadWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Log.Correction
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Pairing NLARootBatch.ExactHead
  NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather NLARootBatch.ReferenceTransport NLARootIndividualReference
  NLARootLocalStagePotential NLAFFTClientCauchyDenseCanonicalData NLARootBatch.ActualTrial NLARootBatch.FactoredPerturbation
  NLARootBatch.Log.Nominal NLARootBatch.Log.Pack
open scoped Matrix.Norms.L2Operator
structure ExitSource {p:Parameters}{r l:ℕ}(D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)
    (lv:Fin p.n→ℕ)(R:Bool→CMatrix p.n)(d F G k bank:ℕ)(a:MachineState):Prop where
  head:HeadMemory D z pick lv R d F G a
  call:CallSource D z a
  dimension:a.indices 130800=p.n
  count:a.indices 130802=k
  bankAddress:a.indices 131202=bank
  records:recordBase p.n bank (k+1)≤a.indices 31
  proxySpan:a.indices 118000+2*(p.n*p.n)≤a.indices 31
  level:a.indices 91010=p.L
  radius:a.registers 106180=p.radius
  delta:a.registers 90000=p.delta
theorem original_trial_and_exit_data {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {p:Parameters}{r l d F G k bank:ℕ}{D:SourceData p.n r l}{z:Fin p.n→ℂ}{pick:Selected D z}{lv:Fin p.n→ℕ}{R:Bool→CMatrix p.n}
    (a:MachineState)(pc:a.pc=0)(src:ExitSource (p:=p) D z pick lv R d F G k bank a)
    (ref:StoredMatrix (D.X₀*diagonal D.eigenvals*D.W₀) 120001 a)
    {score:Fin p.n→ℝ}{flags:Finset (Fin p.n)}(scores:FrozenMeasuredScores (p:=p) D score flags a):
    ∃ t f,execute (materializeTrial sch) t a=some f ∧ Halted (materializeTrial sch) f ∧ t≤trialClock q w p.n r l ∧
      ExitSource (p:=p) D z pick lv R d F G k bank f ∧ StoredMatrix D.B 193006 f ∧ FrozenMeasuredScores (p:=p) D score flags f ∧
      proxyMatrix (physicalE p.n f) (recordBase p.n bank 1) k f.memory=proxyMatrix (physicalE p.n a) (recordBase p.n bank 1) k a.memory ∧
      f.indices 31=adjointEnd (a.indices 31+2*p.n*l) p.n l+4*(p.n*l)+4*(p.n*p.n):=by
  obtain ⟨t,f,ex,hf,paid,addr,front,B,mem,ix,re⟩:=materialize_trial sch hq a pc (source_from_physical_head src.head src.call ref)
  have up:a.indices 31≤f.indices 31:=by rw [front,addr];unfold adjointEnd adjointDest;omega
  have ck(i:ℕ)(h:i∈callSourcePorts):f.indices i=a.indices i:=by
    simp only [callSourcePorts,List.mem_cons,List.not_mem_nil,or_false] at h
    apply ix;simp only [guardedTrialIndex,decide_eq_true_eq];omega
  have hk(i:ℕ)(h:i∈sharedHeadPorts):f.indices i=a.indices i:=by
    simp only [sharedHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at h
    apply ix;simp only [guardedTrialIndex,decide_eq_true_eq];omega
  have ep:=ix 118000 (by decide)
  have eq:physicalE p.n f=physicalE p.n a:=by
    unfold physicalE;rw [ep,←square_raw_matrix,←square_raw_matrix];exact square_read_before src.proxySpan mem
  have live:recordBase p.n (recordBase p.n bank 1) k≤a.indices 31:=by rw [record_shift];exact src.records
  have old:= (prior_matrices_frame (physicalB p.n a) (physicalE p.n a) D.X₀ D.W₀ f.memory a.memory mem live).2
  have data:ExitSource (p:=p) D z pick lv R d F G k bank f:=
    ⟨src.head.move up mem hk,src.call.move ck up mem,(ix _ (by decide)).trans src.dimension,(ix _ (by decide)).trans src.count,
      (ix _ (by decide)).trans src.bankAddress,src.records.trans up,by rw [ep];exact src.proxySpan.trans up,
      (ix _ (by decide)).trans src.level,(re _ (by decide)).trans src.radius,(re _ (by decide)).trans src.delta⟩
  exact ⟨t,f,ex,hf,paid,data,B,scores.after_prefix up mem (ix _ (by decide)) (ix _ (by decide)) (ix _ (by decide)) (re _ (by decide)),eq.symm ▸ old,by omega⟩
end NLARootBatch.Log.Correction
end
