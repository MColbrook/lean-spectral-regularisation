module

public import SpectralRegularisation.Implementation.RootBatchProducedCofactorsAndPairingsWork
public import SpectralRegularisation.Implementation.RootBatchCofactorAndReferenceSourcesWork
public import SpectralRegularisation.Implementation.RootBatchOriginalPairRetainedInputsWork
public import SpectralRegularisation.Implementation.RootBatchExactHeadTableMoveWork
public import SpectralRegularisation.Implementation.RootBatchFastSeparateCofactorPairWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1050000
namespace NLARootBatch.Pairing
open NLAResolventVectorAccuracy Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather NLAFFTClientResolventStoredSourceData
  NLABalancedRecoveryStageSequence

theorem produce_pairings_preserving_reference {n r l X W:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (a:MachineState) (pc:a.pc=0)
    (n0:a.indices 180000=n) (r0:a.indices 181210=r) (l0:a.indices 181211=l)
    (stored:Stored D (a.indices 120004) (a.indices 181212) (a.indices 17) (a.indices 181213) X W a)
    (live:Live n r l (a.indices 120004) (a.indices 181212) (a.indices 17) (a.indices 181213) (a.indices 113707) X W (a.indices 31))
    (nodes:vectorWords n a.memory (a.indices 113707)=z) (apart:∀ i j,z i≠D.eigenvals j):
    ∃ (t:ℕ) (f:MachineState) (pick:Selected D z),execute cofactorsAndPairings t a=some f ∧ Halted cofactorsAndPairings f ∧
      t≤fastCofactorClock n r l (a.indices 113707)+jetTariff n r l+n*queryTariff r l+21*(n*r+r+1)+21*(r*n+n+1)+62 ∧
      CallSource D z f ∧ AbsoluteAdjugateSources D z pick f ∧ a.indices 31≤f.indices 140017 ∧
      f.indices 31=f.indices 140017+2*n ∧
      (∀ i:Fin n,NLAPolynomialDegree.readComplex f.memory (f.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i)) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      ∀ k,k∈heldReferencePorts → k∈heldRawPairPorts → f.indices k=a.indices k:=by
  obtain ⟨u,b,pick,go,hb,cost,S,H,up,old,_,refs⟩:=compute_cofactors_retaining_reference D z a pc n0 r0 l0 stored live nodes apart
  let c:={b with pc:=0}
  have C:CallSource D z c:=⟨S.order,S.right,S.left,S.lambda,S.q,S.f,S.sh,S.queries,S.words,S.target⟩
  have A:AbsoluteAdjugateSources D z pick c:=⟨H.rightWidth,H.leftWidth,H.rawR,H.rawL,H.R,H.L⟩
  obtain ⟨v,f,execF,hf,bill,base,front,words,mem,ix⟩:=exact_original_pairings_framed c rfl C.original A apart
  have grow:c.indices 31≤f.indices 31:=by omega
  have C':CallSource D z f:=C.move (fun k hk=>ix k (by simp only [callSourcePorts,heldRawPairPorts,List.mem_cons,List.not_mem_nil,or_false] at hk ⊢;omega)) grow mem
  have A':AbsoluteAdjugateSources D z pick f:=NLARootBatch.ExactHead.adjugates_move A (fun k hk=>ix k (by simp only [heldRawPairPorts,List.mem_cons,List.not_mem_nil,or_false] at hk ⊢;omega)) grow mem
  exact ⟨_,_,pick,execute_sequence _ _ _ _ _ _ _ go hb execF,halted_sequence _ _ _ hf,by omega,
    ⟨C'.order,C'.right,C'.left,C'.lambda,C'.q,C'.f,C'.sh,C'.queries,C'.words,C'.target⟩,
    ⟨A'.rightWidth,A'.leftWidth,A'.rawR,A'.rawL,A'.R,A'.L⟩,up.trans base,front,words,
    fun x hx=>(mem x (hx.trans_le up)).trans (old x hx),fun k hk hk'=> (ix k hk').trans (refs k hk)⟩
end NLARootBatch.Pairing
end
