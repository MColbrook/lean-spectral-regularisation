module

public import SpectralRegularisation.Implementation.RootBatchRestoredRootHeadSceneWork
public import SpectralRegularisation.Implementation.RootBatchAllNodeHeadAndPairingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAResolventTrueVectors
  NLARootGeneralCandidate NLARootBatch.Pairing NLARootLocalStagePotential NLARootBatch.Gather
  NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix
open NLARootBatch.ExactHead
open NLARootIndividualReference NLARootLocalStagePotential NLARootBatch.ReferencePrecision NLAIndividualReferenceSelector NLAResolventVectorAccuracy
open NLAFFTClientCauchyDenseTailData
open scoped Matrix.Norms.L2Operator
def restoredHeadPairProgram {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w):=sequenceProgram (program restoreQueryPorts) (headAndPairings sch)
theorem emit_matched_root_heads {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {p:Parameters}{j r l d F G:ℕ}{seed current:CMatrix p.n}{ref ready selected:MachineState}
    (obs:RoundObservation p seed current j ref ready selected)(flag:selected.indices 114016=2)
    {R:Bool→CMatrix p.n}(ds:d≤p.n)(D D':SourceData p.n r l)(a b:MachineState)(pc:b.pc=0)
    (rc:a.indices 180000=p.n)(r0:a.indices 181210=r)(l0:a.indices 181211=l)
    (stored:Stored D (a.indices 120004) (a.indices 181212) (a.indices 187610) (a.indices 181213) (a.indices 120002) (a.indices 120003) a)
    (live:Live p.n r l (a.indices 120004) (a.indices 181212) (a.indices 187610) (a.indices 181213) 0 (a.indices 120002) (a.indices 120003) (a.indices 31))
    (source:D'.eigenvals=D.eigenvals ∧ D'.Q=D.Q ∧ D'.F=D.F ∧ D'.S=D.S ∧ D'.X₀=D.X₀ ∧ D'.W₀=D.W₀)
    (high:∀k,k∈sourceQueryPorts → b.indices k=a.indices k)(room:a.indices 31≤b.indices 31)
    (pre:∀x,x<a.indices 31 → b.memory x=a.memory x)(span:b.indices 96081+2*p.n≤b.indices 31)
    (values:D'.eigenvals=physicalValues p.n ref)(W:D'.W₀=physicalW p.n ref)(rad:‖D'.B‖≤3/2)
    (orig:OriginalHeadTables D (fun i=>recordLevel p.L (weight ready i)) R d F G a)(geo:∀k,k∈persistentHeadPorts → b.indices k=a.indices k)
    (fine:∀i,‖NLAPolynomialDegree.readComplex b.memory (b.indices 96081) i.val-D'.μ i‖≤eta p*D'.H⁻¹^(100*p.n)):
    let z:=vectorWords p.n b.memory (b.indices 96081)
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    ∃ (t hr hl:ℕ) (f:MachineState) (pick:Selected D' z),execute (restoredHeadPairProgram sch) t b=some f ∧ Halted (restoredHeadPairProgram sch) f ∧
      t≤fastCofactorClock p.n r l (b.indices 96081)+jetTariff p.n r l+p.n*queryTariff r l+21*(p.n*r+r+1)+21*(r*p.n+p.n+1)+
        wholeClock 32 q w p.n r d hr+wholeClock 32 q w p.n l d hl+operandBill p.n r d p.L+operandBill p.n l d p.L+78 ∧
      CallSource D' z f ∧ HeadMemory D' z pick lv R d F G f ∧
      f.indices 140017+2*p.n≤f.indices 187480 ∧ f.indices 187480+p.n≤f.indices 187481 ∧ f.indices 31=f.indices 187481+p.n ∧
      (∀ j:Fin p.n,NLAPolynomialDegree.readComplex f.memory (f.indices 140017) j.val=sourcePairing D' (z j) (pick.rc j) (pick.lr j)) ∧
      (∀ side j,f.memory (f.indices (leasedSlot side)+j.val)=selectedHeadValue D' z pick lv R ds side j) ∧
      (∀x,x<b.indices 31 → f.memory x=b.memory x) ∧ Function.Injective z ∧ (∀i,‖z i-D'.μ i‖≤D'.H⁻¹^(60*p.n)) ∧ ∀i j,z i≠D'.eigenvals j:=by
  intro z lv
  let c:MachineState:={run restoreQueryPorts b with pc:=0}
  obtain ⟨heads,nr,nl,words,spans,nodes,qptr,dmem,inj,cl,away⟩:=
    head_tables_after_matched_root D D' a b pc rc r0 l0 stored live source high room pre span orig geo fine
  obtain ⟨v,hr,hl,f,pick,run,hf,price,call,M,sep,both,front,pairs,leases,behind⟩:=
    produce_all_node_head_and_pairing sch hq obs flag D' z values W cl rad inj R ds c rfl heads nr nl words spans nodes
  obtain ⟨go,hb,_,_,_,_,keep⟩:=restore_query_ports b pc
  have fr:c.indices 31=b.indices 31:=keep 31 (by decide) (by decide) (by decide)
  rw [show c.indices 113707=b.indices 96081 from qptr] at price
  refine ⟨_,hr,hl,_,pick,execute_sequence (program restoreQueryPorts) (headAndPairings sch) _ _ _ _ _ go hb run,
    halted_sequence _ _ _ hf,?_,relocateCallSource call _,?_,sep,both,front,pairs,leases,
    fun x hx=>(behind x (fr ▸ hx)).trans (dmem x),inj,cl,away⟩
  · change 3+1+v≤_;omega
  · exact M.move (by rfl) (fun _ _=>rfl) (fun _ _=>rfl)
end NLARootBatch.Log.Pack
end
