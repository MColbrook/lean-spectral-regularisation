module

public import SpectralRegularisation.Implementation.RootBatchLeaseExactHeadPairWork
public import SpectralRegularisation.Implementation.RootBatchPublishHeadKeepingPairWork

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
def permanentHeads {q k:ℕ} (sch:NLAFixedRankMatrix.Scheme q k):=sequenceProgram (bothPublishedHeads sch) (program leaseHeadArgs)
theorem permanent_head_pair {q k:ℕ} (sch:NLAFixedRankMatrix.Scheme q k) (hq:2≤q)
    {p:Parameters} {r l j F G d:ℕ} {seed current:CMatrix p.n} {ref ready chose:MachineState}
    (obs:RoundObservation p seed current j ref ready chose) (flag:chose.indices 114016=2)
    (D:SourceData p.n r l) (z:Fin p.n→ℂ) (pick:Selected D z) (values:D.eigenvals=physicalValues p.n ref)
    (W:D.W₀=physicalW p.n ref) (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) (rad:‖D.B‖≤3/2)
    (inj:Function.Injective z) (R:Bool→CMatrix p.n) (size:d≤p.n) (a:MachineState) (pc:a.pc=0):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    HeadMemory D z pick lv R d F G a →
    ∃ (t hr hl:ℕ) (f:MachineState),execute (permanentHeads sch) t a=some f ∧ Halted (permanentHeads sch) f ∧
      t≤wholeClock 32 q k p.n r d hr+wholeClock 32 q k p.n l d hl+operandBill p.n r d p.L+operandBill p.n l d p.L+11 ∧
      a.indices 31≤f.indices 187480 ∧ f.indices 187480+p.n≤f.indices 187481 ∧ f.indices 31=f.indices 187481+p.n ∧
      (∀ side i,f.memory (f.indices (leasedSlot side)+i.val)=selectedHeadValue D z pick lv R size side i) ∧
      HeadMemory D z pick lv R d F G f ∧ (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      ∀ k,k∈sharedHeadPorts++auxiliaryHeadPorts → k≠187430 → k≠187431 → k≠187480 → k≠187481 → f.indices k=a.indices k:=by
  intro lv M
  obtain ⟨u,hr,hl,b,go,hb,cost,start,sep,front,vals,source,old,frame⟩:=both_heads_preserving_pairings_and_cache sch hq obs flag D z pick values W near rad inj R size a pc M
  let c:={b with pc:=0}
  obtain ⟨f,ex,hf,mem,_,ptr,ix⟩:=save_head_pair c rfl
  have fr:f.indices 31=b.indices 31:=ix _ (by decide) (by decide) (by decide)
  have rp:f.indices 187480=b.indices 187430:=ptr false
  have lp:f.indices 187481=b.indices 187431:=ptr true
  have src:HeadMemory D z pick lv R d F G f:=source.move_data (b:=f) fr.ge (fun x _=>congrFun mem x) (fun k hk=>ix k
    (by simp only [headDataPorts,List.mem_cons,List.not_mem_nil,or_false] at hk;omega)
    (by simp only [headDataPorts,List.mem_cons,List.not_mem_nil,or_false] at hk;omega)
    (by simp only [headDataPorts,List.mem_cons,List.not_mem_nil,or_false] at hk;omega))
  refine ⟨_,hr,hl,_,execute_sequence _ _ _ _ _ _ _ go hb ex,halted_sequence _ _ _ hf,by omega,rp.symm ▸ start,?_,?_,?_,?_,?_,?_⟩
  · change f.indices 187480+p.n≤f.indices 187481;rw [rp,lp];exact sep
  · change f.indices 31=f.indices 187481+p.n;rw [fr,lp];exact front
  · intro side i;change f.memory (f.indices (leasedSlot side)+i.val)=_;rw [ptr,mem];exact vals side i
  · exact src.move_data (Nat.le_refl _) (fun _ _=>rfl) (fun _ _=>rfl)
  · intro x hx;exact (congrFun mem x).trans (old x hx)
  · intro k hk s t h1 h2
    have hi:3<k:=by
      rcases List.mem_append.mp hk with h|h
      · simp only [sharedHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at h;omega
      · simp only [auxiliaryHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at h;omega
    exact (ix k hi h1 h2).trans (frame k hk s t)
end NLARootBatch.ExactHead
end
