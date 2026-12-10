module

public import SpectralRegularisation.Implementation.RootBatchActualHeadQueryAddressWork
public import SpectralRegularisation.Implementation.RootBatchReusableMatchedHeadRunWork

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
theorem restored_query_actual_address {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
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
    ∀{t f},execute (restoredHeadPairProgram sch) t b=some f → Halted (restoredHeadPairProgram sch) f → f.indices 113707=b.indices 96081:=by
  intro z lv total out tr halt
  let c:MachineState:={run restoreQueryPorts b with pc:=0}
  obtain ⟨heads,nr,nl,words,spans,nodes,qptr,dmem,inj,cl,away⟩:=
    head_tables_after_matched_root D D' a b pc rc r0 l0 stored live source high room pre span orig geo fine
  obtain ⟨v,hr,hl,f,pick,run,hf,price,call,M,sep,both,front,pairs,leases,behind⟩:=
    produce_all_node_head_and_pairing sch hq obs flag D' z values W cl rad inj R ds c rfl heads nr nl words spans nodes
  obtain ⟨go,hb,_,_,_,_,keep⟩:=restore_query_ports b pc
  have ptr:=head_query_pointer_stable sch hq obs flag D' z values W cl rad inj R ds c rfl heads nr nl words spans nodes run hf
  have full:=execute_sequence _ _ _ _ _ _ _ go hb run
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ tr full halt (halted_sequence _ _ _ hf)).2
  rw [eq];exact ptr.trans qptr
end NLARootBatch.Log.Pack
end
