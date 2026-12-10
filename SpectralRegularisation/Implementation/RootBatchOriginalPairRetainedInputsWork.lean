module

public import SpectralRegularisation.Implementation.RootBatchFastJetSourceFramesWork
public import SpectralRegularisation.Implementation.RootBatchFinalPairSmallFramesWork
public import SpectralRegularisation.Implementation.RootBatchFinalPairQueryTransposeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
namespace NLARootBatch.Pairing
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLAResolventVectorAccuracy NLARootBatch.Gather
  NLABalancedRecoveryStageSequence NLAGeneralRectangularProductWords NLAFFTClientCauchyDenseCanonicalData
theorem exact_original_pairings_framed {n r s:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z} (a:MachineState) (pc:a.pc=0)
    (A:OriginalCauchyArrays D z a) (adj:AbsoluteAdjugateSources D z pick a) (away:∀ i j,z i≠D.eigenvals j):
    ∃ t f,execute exactPairingProgram t a=some f ∧ Halted exactPairingProgram f ∧
      t≤jetTariff n r s+n*queryTariff r s+21*(n*r+r+1)+21*(r*n+n+1)+61 ∧
      a.indices 31≤f.indices 140017 ∧ f.indices 31=f.indices 140017+2*n ∧
      (∀ i:Fin n,NLAPolynomialDegree.readComplex f.memory (f.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i)) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ ∀ k,k∈heldRawPairPorts → f.indices k=a.indices k:=by
  obtain ⟨u,b,first,hb,time,J,grow,keep,stable⟩:=source_to_jet_framed a pc A adj away
  let c:={b with pc:=0}
  have J0:PairInputsAfterJet D z pick c:=⟨J.order,J.rankR,J.rankL,J.leftLive,J.rightLive,J.jetLive,J.left,J.right,J.jet⟩
  obtain ⟨v,d,move,hd,sc,rows,inc,old⟩:=prepare_final_query_rows c rfl J0
  let e:={d with pc:=0}
  have rows0:AllPairArrays D z pick e:=⟨rows.dim,rows.rightRank,rows.leftRank,rows.leftLive,rows.rightLive,rows.jetLive,rows.left,rows.right,rows.jet⟩
  obtain ⟨w,f,go,hf,tt,ptr,top,words,frame⟩:=publish_every_pairing e rfl rows0
  have chain:=execute_sequence _ _ _ _ _ _ _ move hd go
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first hb chain,halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,?_,?_,words,?_,?_⟩
  · change u+1+(v+1+w)≤_;omega
  · change a.indices 31≤f.indices 140017;rw [ptr];exact grow.trans inc
  · change f.indices 31=f.indices 140017+_;rw [ptr,top]
  · intro x hx;exact (frame x (hx.trans_le (grow.trans inc))).trans ((old x (hx.trans_le grow)).trans (keep x hx))
  · intro k hk
    have small:=pair_tail_source_pointers chain k hk
    simp only [heldRawPairPorts,List.mem_cons,List.not_mem_nil,or_false] at hk
    exact small.trans (stable k (by omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega))
end NLARootBatch.Pairing
end
