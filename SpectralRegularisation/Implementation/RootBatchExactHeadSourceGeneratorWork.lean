module

public import SpectralRegularisation.Implementation.RootBatchExactHeadTableMoveWork
public import SpectralRegularisation.Implementation.RootBatchExactHeadInputFramesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAResolventTrueVectors NLARootGeneralCandidate
  NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootIndividualReference NLARootBatch.ReferencePrecision
  NLARootLocalStagePotential NLAIndividualReferenceSelector NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData
def sourceGenerator (left:Bool):=sequenceProgram (gatherFullSource left) (transposeField 187200 (wPort left) 181230 187414)
theorem execute_source_generator {p:Parameters} {r l j F G:ℕ} {seed current:CMatrix p.n} {ref ready chose:MachineState}
    (obs:RoundObservation p seed current j ref ready chose) (flag:chose.indices 114016=2) (D:SourceData p.n r l)
    (W:D.W₀=physicalW p.n ref) (left:Bool) (a:MachineState) (pc:a.pc=0) (dim:a.indices 180000=p.n) (n0:a.indices 187200=p.n)
    (width:a.indices (wPort left)=numeratorWidth left r l):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let w:=numeratorWidth left r l
    SourceView p.n levels D.X₀ D.W₀ D.eigenvals F a → NumeratorInputs D G a → G≤a.indices 31 →
    ∃ t f,execute (sourceGenerator left) t a=some f ∧ Halted (sourceGenerator left) f ∧ t≤23*p.n*w+106*p.n+4519*p.n*p.L+21*(p.n*w+w+1)+41 ∧
      StoredMat (sortedSource D levels left).transpose 187414 f ∧ StoredVec (sortedPoles D levels left) 181231 f ∧ a.indices 31≤f.indices 31 ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ (∀ k,k∈headSourceControl → k≠187414 → f.indices k=a.indices k):=by
  intro levels w view inp fresh
  obtain ⟨v,b,go,hb,tariff,Aptr,Pptr,front,X,y,mem⟩:=full_sorted_source obs flag D W left a pc dim view inp fresh
  change v≤20+23*p.n*w+106*p.n+4519*p.n*p.L at tariff
  change b.indices 181231=a.indices 31+2*(p.n*w) at Pptr
  let c:={b with pc:=0}
  have cnt:c.indices 187200=p.n:=(gather_full_keeps_control left go _ (by decide)).trans n0
  have wid:c.indices (wPort left)=w:=(gather_full_keeps_control left go _ (by cases left <;> decide)).trans width
  have cap:c.indices 181230+2*(p.n*w)≤c.indices 31:=by change b.indices 181230+2*(p.n*w)≤b.indices 31;rw [Aptr,front,Pptr];omega
  have current:a.indices 31≤c.indices 31:=by change a.indices 31≤b.indices 31;rw [front,Pptr];omega
  have pol:StoredVec (sortedPoles D levels left) 181231 c:=⟨y,front.symm.le⟩
  obtain ⟨u,f,trans,hf,price,ptr,ft,mat,old,idx,rr⟩:=transpose_field p.n w (c.indices 181230) 187414 c rfl 187200 (wPort left) 181230
    (by cases left <;> intro k hk <;> simp only [wPort,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hk ⊢ <;> omega)
    (by decide) cnt wid rfl cap
  have grow:c.indices 31≤f.indices 31:=by rw [ft];omega
  have P:=pol.move (idx _ (by decide) (by decide)) grow old
  have actual:rawMatrix c.memory (c.indices 181230) p.n w=sortedSource D levels left:=X
  have A:StoredMat (sortedSource D levels left).transpose 187414 f:=⟨mat.trans (congrArg Matrix.transpose actual),by change f.indices 187414+2*(w*p.n)≤f.indices 31;rw [ptr,ft];nlinarith⟩
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hb trans,halted_sequence _ _ _ hf,by omega,⟨A.data,A.span⟩,⟨P.data,P.span⟩,current.trans grow,?_,?_⟩
  · intro x hx;exact (old x (hx.trans_le current)).trans (mem x hx)
  · intro k hk ne
    have h:=gather_full_keeps_control left go k hk
    simp only [headSourceControl,List.mem_cons,List.not_mem_nil,or_false] at hk
    exact (idx k (by omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)).trans h
end NLARootBatch.ExactHead
end
