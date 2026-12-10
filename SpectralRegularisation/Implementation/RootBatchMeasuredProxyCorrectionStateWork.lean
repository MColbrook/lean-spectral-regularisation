module

public import SpectralRegularisation.Implementation.RootBatchCorrectMeasuredCappedCountWork
public import SpectralRegularisation.Implementation.RootBatchTerminalProxyPreservesSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace NLARootBatch.Log.Correction
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Pairing
  NLARootBatch.ExactHead NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather NLARootBatch.ReferenceTransport
  NLAFFTClientCauchyDenseCanonicalData NLARootIndividualReference NLARootLocalStagePotential NLARootReferenceContinuation
  NLARootGeneralGenerator NLARootBatch.MixedReference NLAMatrixMemoryRefinement NLAUniformThinProductRoot NLARootBatch.Log.Nominal
open scoped Matrix.Norms.L2Operator
theorem square_raw_matrix (m:ℕ→ℝ)(base n:ℕ):readMatrix m base n=rawMatrix m base n n:=by
  funext i j
  change NLAMatrixBlockGather.complexWord m base (n*i.val+j.val)=NLAPolynomialDegree.readComplex m base (i.val*n+j.val)
  rw [Nat.mul_comm n i.val];rfl
theorem terminal_recorded_proxy_operands {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {p:Parameters}{r l d F G k bank:ℕ}{D:SourceData p.n r l}{z:Fin p.n→ℂ}{pick:Selected D z}{lv:Fin p.n→ℕ}{R:Bool→CMatrix p.n}
    (a:MachineState)(pc:a.pc=0)(dim:a.indices 130800=p.n)(count:a.indices 130802=k)(base:a.indices 131202=bank)
    (live:recordBase p.n bank (k+1)≤a.indices 31)(oldE:a.indices 118000+2*(p.n*p.n)≤a.indices 31)
    (call:CallSource D z a)(head:HeadMemory D z pick lv R d F G a)
    {score:Fin p.n→ℝ}{flags:Finset (Fin p.n)}(frozen:FrozenMeasuredScores (p:=p) D score flags a)
    (stop:a.indices 114013≤a.indices 107700)(tol:a.registers 90000=p.delta)
    (B:rawMatrix a.memory (a.indices 193006) p.n p.n=D.B)(bt:a.indices 193006+2*(p.n*p.n)≤a.indices 31):
    ∃ t f,execute (materializeProxy sch) t a=some f ∧ Halted (materializeProxy sch) f ∧
      t≤rootClock q w p.n k+18*(p.n*p.n)+k*(30*p.n+5)+52 ∧
      f.indices 31=a.indices 31+4*(p.n*k)+4*(p.n*p.n) ∧
      rawMatrix f.memory (f.indices 187736) p.n p.n=proxyMatrix (physicalE p.n a) (recordBase p.n bank 1) k a.memory ∧
      f.indices 187736+2*(p.n*p.n)≤f.indices 31 ∧
      rawMatrix f.memory (f.indices 193006) p.n p.n=D.B ∧ f.indices 193006+2*(p.n*p.n)≤f.indices 31 ∧
      CallSource D z f ∧ HeadMemory D z pick lv R d F G f ∧ FrozenMeasuredScores (p:=p) D score flags f ∧
      f.indices 114013≤f.indices 107700 ∧ f.registers 90000=p.delta:=by
  obtain ⟨t,f,ex,hf,paid,out,front,data,old,ix,re⟩:=materialize_recorded_proxy sch hq a pc dim count base live oldE
  have up:a.indices 31≤f.indices 31:=by omega
  have trial:f.indices 193006=a.indices 193006:=ix _ (by decide) (by decide)
  have oldB:=square_read_before bt old
  rw [square_raw_matrix,square_raw_matrix] at oldB
  have st:=frozen.after_prefix up old (ix _ (by decide) (by decide)) (ix _ (by decide) (by decide)) (ix _ (by decide) (by decide)) (re _ (by decide) (by decide))
  have ck(i:ℕ)(h:i∈callSourcePorts):f.indices i=a.indices i:=by
    simp only [callSourcePorts,List.mem_cons,List.not_mem_nil,or_false] at h;apply ix <;> omega
  have hk(i:ℕ)(h:i∈sharedHeadPorts):f.indices i=a.indices i:=by
    simp only [sharedHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at h;apply ix <;> omega
  refine ⟨t,f,ex,hf,paid,by omega,?_,front.ge,?_,trial.symm ▸ bt.trans up,call.move ck up old,head.move up old hk,st,?_,(re _ (by decide) (by decide)).trans tol⟩
  · rw [←square_raw_matrix];exact data
  · rw [trial,oldB,B]
  · rw [ix 114013 (by decide) (by decide),ix 107700 (by decide) (by decide)];exact stop
end NLARootBatch.Log.Correction
end
