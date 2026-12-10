module

public import SpectralRegularisation.Implementation.RootBatchCofactorReferenceAddressesWork
public import SpectralRegularisation.Implementation.RootBatchAllNodeHeadAndPairingWork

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
open NLAGeneralRectangularProductWords NLARootBatch.Pairing NLAResolventVectorAccuracy NLAFFTClientResolventStoredSourceData
open scoped Matrix.Norms.L2Operator
open NLARootBatch.Log.Pack
theorem all_heads_keep_reference_addresses {q k:ℕ} (sch:NLAFixedRankMatrix.Scheme q k) (hq:2≤q)
    {p:Parameters} {r l j F G d X0 W0:ℕ} {seed current:CMatrix p.n} {ref ready chose:MachineState}
    (obs:RoundObservation p seed current j ref ready chose) (flag:chose.indices 114016=2)
    (D:SourceData p.n r l) (z:Fin p.n→ℂ) (values:D.eigenvals=physicalValues p.n ref)
    (W:D.W₀=physicalW p.n ref) (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) (rad:‖D.B‖≤3/2)
    (inj:Function.Injective z) (R:Bool→CMatrix p.n) (size:d≤p.n) (a:MachineState) (pc:a.pc=0):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    OriginalHeadTables D lv R d F G a → a.indices 181210=r → a.indices 181211=l →
    Stored D (a.indices 120004) (a.indices 181212) (a.indices 17) (a.indices 181213) X0 W0 a →
    Live p.n r l (a.indices 120004) (a.indices 181212) (a.indices 17) (a.indices 181213) (a.indices 113707) X0 W0 (a.indices 31) →
    vectorWords p.n a.memory (a.indices 113707)=z →
    ∃ (t hr hl:ℕ) (f:MachineState) (pick:Selected D z),execute (headAndPairings sch) t a=some f ∧ Halted (headAndPairings sch) f ∧
      t≤fastCofactorClock p.n r l (a.indices 113707)+jetTariff p.n r l+p.n*queryTariff r l+21*(p.n*r+r+1)+21*(r*p.n+p.n+1)+
        wholeClock 32 q k p.n r d hr+wholeClock 32 q k p.n l d hl+operandBill p.n r d p.L+operandBill p.n l d p.L+74 ∧
      CallSource D z f ∧ HeadMemory D z pick lv R d F G f ∧
      f.indices 140017+2*p.n≤f.indices 187480 ∧ f.indices 187480+p.n≤f.indices 187481 ∧ f.indices 31=f.indices 187481+p.n ∧
      (∀ j:Fin p.n,NLAPolynomialDegree.readComplex f.memory (f.indices 140017) j.val=sourcePairing D (z j) (pick.rc j) (pick.lr j)) ∧
      (∀ side j,f.memory (f.indices (leasedSlot side)+j.val)=selectedHeadValue D z pick lv R size side j) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ ∀i∈persistentHeadPorts,f.indices i=a.indices i:=by
  intro lv orig right left stored live nodes
  have away:∀ i j,z i≠D.eigenvals j:=(NLARootBatch.Packed.matched_selected_node_geometry D z near rad).2
  obtain ⟨u,b,pick,go,hb,first,C,H,base,B,pair,old,pairKeep⟩:=pair_inputs_keep_original_addresses D z lv R a pc orig right left stored live nodes away
  let c:={b with pc:=0}
  have H0:HeadMemory D z pick lv R d F G c:=H.move_data (Nat.le_refl _) (fun _ _=>rfl) (fun _ _=>rfl)
  have C0:CallSource D z c:=C.move (fun _ _=>rfl) (Nat.le_refl _) (fun _ _=>rfl)
  obtain ⟨v,hr,hl,f,ex,hf,last,start,sep,front,words,M,mem,ix⟩:=permanent_head_pair sch hq obs flag D z pick values W near rad inj R size c rfl H0
  have lease:f.indices 140017=b.indices 140017:=ix _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have up:c.indices 31≤f.indices 31:=by omega
  have src:=C0.move (b:=f) (fun k hk=>ix k
    (by simp only [callSourcePorts,sharedHeadPorts,auxiliaryHeadPorts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hk ⊢;omega)
    (by simp only [callSourcePorts,List.mem_cons,List.not_mem_nil,or_false] at hk;omega)
    (by simp only [callSourcePorts,List.mem_cons,List.not_mem_nil,or_false] at hk;omega)
    (by simp only [callSourcePorts,List.mem_cons,List.not_mem_nil,or_false] at hk;omega)
    (by simp only [callSourcePorts,List.mem_cons,List.not_mem_nil,or_false] at hk;omega)) up mem
  have before:a.indices 31≤b.indices 31:=by omega
  refine ⟨_,hr,hl,_,pick,execute_sequence _ _ _ _ _ _ _ go hb ex,halted_sequence _ _ _ hf,by omega,
    src.move (fun _ _=>rfl) (Nat.le_refl _) (fun _ _=>rfl),M.move_data (Nat.le_refl _) (fun _ _=>rfl) (fun _ _=>rfl),?_,sep,front,?_,words,
    (fun x hx=>(mem x (hx.trans_le before)).trans (old x hx)),?_⟩
  · change f.indices 140017+2*p.n≤f.indices 187480;rw [lease,←B];exact start
  · intro j;change NLAPolynomialDegree.readComplex f.memory (f.indices 140017) j.val=_;rw [lease];apply Eq.trans _ (pair j)
    apply read_prefix _ _ _ _ _ mem;change _≤b.indices 31;rw [B];have:=j.isLt;omega
  · intro i hi
    have hc:f.indices i=c.indices i:=by
      apply ix <;> simp only [persistentHeadPorts,sharedHeadPorts,auxiliaryHeadPorts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢ <;> omega
    exact hc.trans (pairKeep i hi)
end NLARootBatch.ExactHead
end
