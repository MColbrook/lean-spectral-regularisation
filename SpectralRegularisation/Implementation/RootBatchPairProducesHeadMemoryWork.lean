module

public import SpectralRegularisation.Implementation.RootBatchInitialPairWithReferenceFrameWork
public import SpectralRegularisation.Implementation.RootBatchPermanentExactHeadPairWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLARootBatch.Gather NLARootBatch.ReferenceTransport
  NLARootBatch.Pairing NLAFFTClientCauchyDenseCanonicalData NLAResolventVectorAccuracy NLAFFTClientResolventStoredSourceData
structure OriginalHeadTables {n r l:ℕ} (D:SourceData n r l) (lv:Fin n→ℕ) (R:Bool→CMatrix n) (d F G:ℕ) (a:MachineState):Prop where
  dim:a.indices 180000=n
  cut:a.indices 185150=d
  bank:∀ side,StoredMat (R side).transpose (trianglePort side) a
  source:SourceView n lv D.X₀ D.W₀ D.eigenvals F a
  numer:NumeratorInputs D G a
  bound:G≤a.indices 31
theorem pair_inputs_for_heads {n r l d F G X W:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (lv:Fin n→ℕ) (R:Bool→CMatrix n)
    (a:MachineState) (pc:a.pc=0) (orig:OriginalHeadTables D lv R d F G a)
    (r0:a.indices 181210=r) (l0:a.indices 181211=l)
    (stored:Stored D (a.indices 120004) (a.indices 181212) (a.indices 17) (a.indices 181213) X W a)
    (live:Live n r l (a.indices 120004) (a.indices 181212) (a.indices 17) (a.indices 181213) (a.indices 113707) X W (a.indices 31))
    (nodes:vectorWords n a.memory (a.indices 113707)=z) (apart:∀ i j,z i≠D.eigenvals j):
    ∃ (t:ℕ) (f:MachineState) (pick:Selected D z),execute cofactorsAndPairings t a=some f ∧ Halted cofactorsAndPairings f ∧
      t≤fastCofactorClock n r l (a.indices 113707)+jetTariff n r l+n*queryTariff r l+21*(n*r+r+1)+21*(r*n+n+1)+62 ∧
      CallSource D z f ∧ HeadMemory D z pick lv R d F G f ∧ a.indices 31≤f.indices 140017 ∧ f.indices 31=f.indices 140017+2*n ∧
      (∀ i:Fin n,NLAPolynomialDegree.readComplex f.memory (f.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i)) ∧
      ∀ x,x<a.indices 31 → f.memory x=a.memory x:=by
  obtain ⟨t,f,pick,go,hf,cost,C,A,base,fin,words,old,frame⟩:=produce_pairings_preserving_reference D z a pc orig.dim r0 l0 stored live nodes apart
  have up:a.indices 31≤f.indices 31:=by omega
  have keep(k:ℕ)(hk:k∈[114003,114352,120002,120003,120004,178111,178241,180000,181210,181211,181212,181213,185150]):f.indices k=a.indices k:=
    frame k (by simp only [heldReferencePorts,List.mem_cons,List.not_mem_nil,or_false] at hk ⊢;omega)
      (by simp only [heldRawPairPorts,List.mem_cons,List.not_mem_nil,or_false] at hk ⊢;omega)
  have V:=orig.source.transport (orig.source.live.trans up) (fun x hx=>old x (hx.trans_le orig.source.live))
    (fun k hk=>keep k (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk ⊢;omega))
  have B:=orig.numer.transport (fun x hx=>old x (hx.trans_le orig.bound))
    (fun k hk=>keep k (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk ⊢;omega))
  refine ⟨t,f,pick,go,hf,cost,C,⟨(keep _ (by decide)).trans orig.dim,C.order,(keep _ (by decide)).trans orig.cut,A,
    ⟨C.target,C.queries⟩,?_,V,B,orig.bound.trans up⟩,base,fin,words,old⟩
  intro side;exact (orig.bank side).move (keep _ (by cases side <;> decide)) up old
end NLARootBatch.ExactHead
end
