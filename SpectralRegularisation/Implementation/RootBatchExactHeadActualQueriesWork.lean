module

public import SpectralRegularisation.Implementation.RootBatchExactHeadTableMoveWork
public import SpectralRegularisation.Implementation.RootBatchExactHeadInputFramesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather
  NLARootBatch.ReferenceTransport NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData
def selectedCoordinates {n r l:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (pick:Selected D z) (left:Bool):Matrix (Fin (numeratorWidth left r l)) (Fin n) ℂ:=by
  cases left
  · exact actualRightC D z pick
  · exact actualLeftC D z pick
def orientedNodes {n:ℕ} (left:Bool) (z:Fin n→ℂ):Fin n→ℂ:=if left then fun i=>star (z i) else z
def queryGenerators (left:Bool):Program:=if left then sequenceProgram (conjugateField true) (conjugateField false) else rightCoeffs
def queryKeep:List ℕ:=[187200,185150,181210,181211,181231,187414,187416]
theorem actual_query_generators {n r l:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (pick:Selected D z) (left:Bool)
    (a:MachineState) (pc:a.pc=0) (dim:a.indices 187200=n) (raw:AbsoluteAdjugateSources D z pick a) (nodes:StoredVec z 113707 a):
    ∃ t f,execute (queryGenerators left) t a=some f ∧ Halted (queryGenerators left) f ∧ t≤42*(n*numeratorWidth left r l+n+1) ∧
      StoredMat (selectedCoordinates D z pick left).transpose 187412 f ∧ StoredVec (orientedNodes left z) (targetPort left) f ∧
      a.indices 31≤f.indices 31 ∧ (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ ∀ k,k∈queryKeep → f.indices k=a.indices k:=by
  cases left
  · obtain ⟨u,f,go,hf,price,ptr,top,vals,old,idx⟩:=raw_right_coefficients D z pick a pc dim raw
    have up:a.indices 31≤f.indices 31:=by rw [top,ptr];omega
    have target:=nodes.move (idx _ (by decide) (by decide)) up old
    refine ⟨u,f,go,hf,?_,⟨vals,?_⟩,target,up,old,?_⟩
    · change u≤42*(n*r+n+1);rw [Nat.mul_comm r n] at price;omega
    · show f.indices 187412+2*(n*r)≤f.indices 31;rw [top,Nat.mul_comm n r]
    · intro k hk;simp only [queryKeep,List.mem_cons,List.not_mem_nil,or_false] at hk
      apply idx
      · omega
      · simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  · obtain ⟨v,b,go,hb,price,ptr,top,vals,old,idx⟩:=raw_left_coefficients D z pick a pc dim raw
    have up:a.indices 31≤b.indices 31:=by rw [top,ptr];omega
    have prb:StoredMat (actualLeftC D z pick).transpose 187412 b:=⟨vals,top.symm.le⟩
    have target:=nodes.move (conjugate_field_old_targets _ go _ (by decide)) up old
    let c:={b with pc:=0}
    have dim2:c.indices 187200=n:=(idx _ (by decide) (by decide)).trans dim
    obtain ⟨u,f,sgn,hf,bill,base,front,words,mem,ix⟩:=conjugate_target_nodes z c rfl dim2 target.span target.data
    have up2:c.indices 31≤f.indices 31:=by rw [front,base];omega
    have P:StoredMat (actualLeftC D z pick).transpose 187412 c:=⟨prb.data,prb.span⟩
    have Q:=P.move (ix _ (by decide) (by decide)) up2 mem
    refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hb sgn,halted_sequence _ _ _ hf,?_,⟨Q.data,Q.span⟩,
      ⟨words,front.symm.le⟩,up.trans up2,fun x hx=>(mem x (hx.trans_le up)).trans (old x hx),?_⟩
    · change v+1+u≤42*(n*l+n+1);omega
    · intro k hk;simp only [queryKeep,List.mem_cons,List.not_mem_nil,or_false] at hk
      exact (ix k (by omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)).trans
        (idx k (by omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega))
end NLARootBatch.ExactHead
end
