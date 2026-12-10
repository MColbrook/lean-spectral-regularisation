module

public import SpectralRegularisation.Implementation.RootBatchActualFastCofactorProducerWork
public import SpectralRegularisation.Implementation.RootBatchFastAdjointProtectedRangeWork
public import SpectralRegularisation.Implementation.RootBatchCofactorReferenceSourceFrameWork
public import SpectralRegularisation.Implementation.RootBatchFastSeparateCofactorPairWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1050000
namespace NLARootBatch.Pairing
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather NLAFFTClientResolventStoredSourceData
  NLABalancedRecoveryStageSequence
private theorem moveCall {n r l:ℕ} {D:SourceData n r l} {z:Fin n→ℂ} {a:MachineState} (h:CallSource D z a) (k:ℕ):CallSource D z (relocateState k a):=
  ⟨h.order,h.right,h.left,h.lambda,h.q,h.f,h.sh,h.queries,h.words,h.target⟩
private theorem moveAdj {n r l:ℕ} {D:SourceData n r l} {z:Fin n→ℂ} {p:Selected D z} {a:MachineState} (h:AbsoluteAdjugateSources D z p a) (k:ℕ):
    AbsoluteAdjugateSources D z p (relocateState k a):=⟨h.rightWidth,h.leftWidth,h.rawR,h.rawL,h.R,h.L⟩
theorem compute_cofactors_retaining_reference {n r l X W:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (a:MachineState) (pc:a.pc=0)
    (n0:a.indices 180000=n) (r0:a.indices 181210=r) (l0:a.indices 181211=l)
    (stored:Stored D (a.indices 120004) (a.indices 181212) (a.indices 17) (a.indices 181213) X W a)
    (live:Live n r l (a.indices 120004) (a.indices 181212) (a.indices 17) (a.indices 181213) (a.indices 113707) X W (a.indices 31))
    (nodes:vectorWords n a.memory (a.indices 113707)=z) (apart:∀ i j,z i≠D.eigenvals j):
    ∃ (t:ℕ) (f:MachineState) (pick:Selected D z),execute actualFastCofactors t a=some f ∧ Halted actualFastCofactors f ∧
      t≤fastCofactorClock n r l (a.indices 113707) ∧ CallSource D z f ∧ AbsoluteAdjugateSources D z pick f ∧
      a.indices 31≤f.indices 31 ∧ (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ (∀ k,185000≤k → (k<187170 ∨ 187202<k) → f.indices k=a.indices k) ∧ ∀ k,k∈heldReferencePorts → f.indices k=a.indices k:=by
  obtain ⟨u,b,init,ib,first,B,up,mem,rc,lc,ix⟩:=actual_fast_adjoint_source_protected D z a pc n0 r0 l0 stored live nodes
  let c:={b with pc:=0}
  have C:CallSource D z c:=⟨B.order,B.right,B.left,B.lambda,B.q,B.f,B.sh,B.queries,B.words,B.target⟩
  obtain ⟨v,f,pk,go,hf,price,S,adj,grow,old,idx,rr⟩:=execute_fast_query_pair D z c rfl C rc lc apart
  have ptr:c.indices 113707=a.indices 113707:=show b.indices 113707=a.indices 113707 from cofactor_query_pointer init
  rw [ptr] at price
  refine ⟨_,_,pk,execute_sequence _ _ _ _ _ _ _ init ib go,halted_sequence _ _ _ hf,
    by unfold fastCofactorClock;omega,moveCall S _,moveAdj adj _,up.trans grow,fun x hx=>(old x (hx.trans_le up)).trans (mem x hx),
    fun k hk safe=>(idx k (by omega) (by omega) (by omega)).trans (ix k hk safe),?_⟩
  intro k hk
  have skip:=initial_adjoint_preserves_sources init k hk
  simp only [heldReferencePorts,List.mem_cons,List.not_mem_nil,or_false] at hk
  exact (idx k (by omega) (by omega) (by omega)).trans skip
end NLARootBatch.Pairing
end
