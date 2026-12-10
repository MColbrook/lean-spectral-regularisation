module

public import SpectralRegularisation.Implementation.RootBatchPublishPhysicalHeadWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLARootBatch.Gather NLARootBatch.ReferenceTransport
  NLARootBatch.ReferencePrecision NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence
  NLANaturalIndexCode NLAFFTClientCauchyDenseCanonicalData
open NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseTailData
open scoped Matrix.Norms.L2Operator
def bothPublishedHeads {q k:ℕ} (sch:NLAFixedRankMatrix.Scheme q k):=sequenceProgram (publishedHead sch false) (publishedHead sch true)
theorem both_reference_head_squares {q k:ℕ} (sch:NLAFixedRankMatrix.Scheme q k) (hq:2≤q)
    {p:Parameters} {r l j F G d:ℕ} {seed current:CMatrix p.n} {ref ready chose:MachineState}
    (obs:RoundObservation p seed current j ref ready chose) (flag:chose.indices 114016=2)
    (D:SourceData p.n r l) (z:Fin p.n→ℂ) (pick:Selected D z) (values:D.eigenvals=physicalValues p.n ref)
    (W:D.W₀=physicalW p.n ref) (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) (rad:‖D.B‖≤3/2)
    (inj:Function.Injective z) (R:Bool→CMatrix p.n) (size:d≤p.n) (a:MachineState) (pc:a.pc=0):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    HeadMemory D z pick lv R d F G a →
    ∃ (t hr hl:ℕ) (f:MachineState),execute (bothPublishedHeads sch) t a=some f ∧ Halted (bothPublishedHeads sch) f ∧
      t≤wholeClock 32 q k p.n r d hr+wholeClock 32 q k p.n l d hl+operandBill p.n r d p.L+operandBill p.n l d p.L+7 ∧
      a.indices 31≤f.indices 187430 ∧ f.indices 187430+p.n≤f.indices 187431 ∧ f.indices 31=f.indices 187431+p.n ∧
      (∀ side i,f.memory (f.indices (headSlot side)+i.val)=selectedHeadValue D z pick lv R size side i) ∧
      HeadMemory D z pick lv R d F G f ∧ (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      ∀ k,k∈sharedHeadPorts → k≠187430 → k≠187431 → f.indices k=a.indices k:=by
  intro lv M
  obtain ⟨u,hr,b,go,hb,bu,base,ft,word,Mb,old,ix⟩:=publish_reference_head sch hq obs flag D z pick values W near rad inj false R size a pc M
  let c:={b with pc:=0}
  have Mc:HeadMemory D z pick lv R d F G c:=Mb.move_data (Nat.le_refl _) (fun _ _=>rfl) (fun _ _=>rfl)
  obtain ⟨v,hl,f,ex,hf,bv,base',ft',word',Mf,old',ix'⟩:=publish_reference_head sch hq obs flag D z pick values W near rad inj true R size c rfl Mc
  have saved:f.indices 187430=b.indices 187430:=ix' _ (by decide) (by decide)
  change a.indices 31≤b.indices 187430 at base
  change b.indices 31=b.indices 187430+p.n at ft
  change b.indices 31≤f.indices 187431 at base'
  change f.indices 31=f.indices 187431+p.n at ft'
  have up:a.indices 31≤b.indices 31:=by omega
  change u≤wholeClock 32 q k p.n r d hr+operandBill p.n r d p.L+3 at bu
  change v≤wholeClock 32 q k p.n l d hl+operandBill p.n l d p.L+3 at bv
  refine ⟨_,hr,hl,_,execute_sequence _ _ _ _ _ _ _ go hb ex,halted_sequence _ _ _ hf,by omega,
    saved.symm ▸ base,?_,ft',?_,?_,fun x hx=>(old' x (hx.trans_le up)).trans (old x hx),?_⟩
  · change f.indices 187430+p.n≤f.indices 187431;omega
  · intro side i;cases side
    · change f.memory (f.indices 187430+i.val)=_
      rw [saved];exact (old' _ (by change b.indices 187430+i.val<b.indices 31;have:=i.isLt;omega)).trans (word i)
    · exact word' i
  · exact Mf.move_data (Nat.le_refl _) (fun _ _=>rfl) (fun _ _=>rfl)
  · intro k hk right left;exact (ix' k hk left).trans (ix k hk right)
end NLARootBatch.ExactHead
end
