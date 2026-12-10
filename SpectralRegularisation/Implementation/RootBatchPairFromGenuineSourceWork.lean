module

public import SpectralRegularisation.Implementation.RootBatchCauchyRawSourceTransposeWork
public import SpectralRegularisation.Implementation.RootBatchFinalPairQueryTransposeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1300000
namespace NLARootBatch.Pairing
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLAResolventVectorAccuracy NLARootBatch.Gather
  NLABalancedRecoveryStageSequence NLAGeneralRectangularProductWords NLAFFTClientCauchyDenseCanonicalData
def sourceAndJet:=sequenceProgram orientCauchySource pointOrderedDerivatives
def exactPairingProgram:=sequenceProgram sourceAndJet (sequenceProgram transposeRightRows publishedPairSum)
def jetTariff (n r s:ℕ):ℕ:=NLALocalIterationCauchyMatrixRuntime.rateConstant*r*s*(n+n+4)*(NLAFFTClientScalarLogBounds.logSize (n+n+4))^5+
  6*s+37+43*(s*r*n+n+1)+36
theorem source_to_jet {n r s:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z} (a:MachineState) (pc:a.pc=0)
    (A:OriginalCauchyArrays D z a) (adj:AbsoluteAdjugateSources D z pick a) (away:∀ i j,z i≠D.eigenvals j):
    ∃ t f,execute sourceAndJet t a=some f ∧ Halted sourceAndJet f ∧ t≤21*(n*r+r+1)+jetTariff n r s+28 ∧
      PairInputsAfterJet D z pick f ∧ a.indices 31≤f.indices 31 ∧ ∀ x,x<a.indices 31 → f.memory x=a.memory x:=by
  obtain ⟨v,b,prep,hp,tariff,B,grow,kept,ports,rr⟩:=orient_cauchy_source a pc A
  let c:={b with pc:=0}
  have B0:DerivativeInputs D z c:=⟨B.dim,B.queries,B.leftRank,B.rightRank,⟨B.live.poles,B.live.right,B.live.left,B.live.query⟩,B.query,B.pole,B.left,B.right⟩
  obtain ⟨u,g,jet,hj,ctime,J,up,live,old,ix,rg⟩:=point_ordered_derivatives_live D z away c rfl B0
  have top:a.indices 31≤g.indices 31:=grow.trans up
  have memory (x:ℕ) (hx:x<a.indices 31):g.memory x=a.memory x:=(old x (hx.trans_le grow)).trans (kept x hx)
  have same (k:ℕ) (key:k∈[113711,113712,187200,187201,187202]):g.indices k=a.indices k:=by
    have hi:113200≤k:=by simp only [List.mem_cons,List.not_mem_nil,or_false] at key;omega
    have safe:k∉[187180,187181,187182,187183]:=by simp only [List.mem_cons,List.not_mem_nil,or_false] at key ⊢;omega
    exact (ix k hi).trans (ports k hi safe)
  have data:PairInputsAfterJet D z pick g:=by
    refine ⟨(same _ (by decide)).trans A.size,(same _ (by decide)).trans A.rankR,(same _ (by decide)).trans A.rankL,?_,?_,live,?_,?_,fun i α β=>J α β i⟩
    · rw [same _ (by decide)];exact adj.rawL.trans top
    · rw [same _ (by decide)];exact adj.rawR.trans top
    · intro i α;rw [same 113712 (by decide)];apply Eq.trans _ (adj.L i α);apply read_prefix _ _ _ _ _ memory
      exact (left_end _ n s i.val α.val i.isLt α.isLt).trans (by simpa [Nat.mul_assoc] using adj.rawL)
    · intro β i;rw [same 113711 (by decide)];apply Eq.trans _ (adj.R β i);apply read_prefix _ _ _ _ _ memory
      exact (left_end _ r n β.val i.val β.isLt i.isLt).trans (by simpa [Nat.mul_assoc] using adj.rawR)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep hp jet,halted_sequence _ _ _ hj,?_,
    ⟨data.order,data.rankR,data.rankL,data.leftLive,data.rightLive,data.jetLive,data.left,data.right,data.jet⟩,top,memory⟩
  change v+1+u≤_;change u≤jetTariff n r s at ctime;omega
theorem exact_original_pairings {n r s:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z} (a:MachineState) (pc:a.pc=0)
    (A:OriginalCauchyArrays D z a) (adj:AbsoluteAdjugateSources D z pick a) (away:∀ i j,z i≠D.eigenvals j):
    ∃ t f,execute exactPairingProgram t a=some f ∧ Halted exactPairingProgram f ∧
      t≤jetTariff n r s+n*queryTariff r s+21*(n*r+r+1)+21*(r*n+n+1)+61 ∧
      a.indices 31≤f.indices 140017 ∧ f.indices 31=f.indices 140017+2*n ∧
      (∀ i:Fin n,NLAPolynomialDegree.readComplex f.memory (f.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i)) ∧
      ∀ x,x<a.indices 31 → f.memory x=a.memory x:=by
  obtain ⟨u,b,first,hb,time,J,grow,keep⟩:=source_to_jet a pc A adj away
  let c:={b with pc:=0}
  have J0:PairInputsAfterJet D z pick c:=⟨J.order,J.rankR,J.rankL,J.leftLive,J.rightLive,J.jetLive,J.left,J.right,J.jet⟩
  obtain ⟨v,d,move,hd,sc,rows,inc,old⟩:=prepare_final_query_rows c rfl J0
  let e:={d with pc:=0}
  have rows0:AllPairArrays D z pick e:=⟨rows.dim,rows.rightRank,rows.leftRank,rows.leftLive,rows.rightLive,rows.jetLive,rows.left,rows.right,rows.jet⟩
  obtain ⟨w,f,go,hf,tt,ptr,top,words,frame⟩:=publish_every_pairing e rfl rows0
  have chain:=execute_sequence _ _ _ _ _ _ _ move hd go
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first hb chain,halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,?_,?_,words,?_⟩
  · change u+1+(v+1+w)≤_;omega
  · change a.indices 31≤f.indices 140017;rw [ptr];exact grow.trans inc
  · change f.indices 31=f.indices 140017+_;rw [ptr,top]
  · intro x hx;exact (frame x (hx.trans_le (grow.trans inc))).trans ((old x (hx.trans_le grow)).trans (keep x hx))
end NLARootBatch.Pairing
end
