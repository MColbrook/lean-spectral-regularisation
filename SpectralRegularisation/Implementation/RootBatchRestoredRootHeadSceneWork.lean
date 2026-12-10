module

public import SpectralRegularisation.Implementation.RootBatchOriginalGrowingHeadTablesWork
public import SpectralRegularisation.Implementation.RootBatchRestoreGrowingQueryPortsWork
public import SpectralRegularisation.Implementation.RootBatchGrowingQueryGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAResolventTrueVectors
  NLARootGeneralCandidate NLARootBatch.Pairing NLARootLocalStagePotential NLARootBatch.Gather
  NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix
open NLARootBatch.ExactHead
theorem head_tables_after_matched_root {p:Parameters}{r l d F G:ℕ}{lv:Fin p.n→ℕ}{R:Bool→CMatrix p.n}(D D':SourceData p.n r l)(a b:MachineState)(pc:b.pc=0)
    (rc:a.indices 180000=p.n)(r0:a.indices 181210=r)(l0:a.indices 181211=l)
    (stored:Stored D (a.indices 120004) (a.indices 181212) (a.indices 187610) (a.indices 181213) (a.indices 120002) (a.indices 120003) a)
    (live:Live p.n r l (a.indices 120004) (a.indices 181212) (a.indices 187610) (a.indices 181213) 0 (a.indices 120002) (a.indices 120003) (a.indices 31))
    (source:D'.eigenvals=D.eigenvals ∧ D'.Q=D.Q ∧ D'.F=D.F ∧ D'.S=D.S ∧ D'.X₀=D.X₀ ∧ D'.W₀=D.W₀)
    (high:∀k,k∈sourceQueryPorts → b.indices k=a.indices k)(room:a.indices 31≤b.indices 31)
    (pre:∀x,x<a.indices 31 → b.memory x=a.memory x)(span:b.indices 96081+2*p.n≤b.indices 31)
    (orig:OriginalHeadTables D lv R d F G a)(geo:∀k,k∈persistentHeadPorts → b.indices k=a.indices k)
    (fine:∀i,‖NLAPolynomialDegree.readComplex b.memory (b.indices 96081) i.val-D'.μ i‖≤eta p*D'.H⁻¹^(100*p.n)):
    let z:=vectorWords p.n b.memory (b.indices 96081)
    let c:MachineState:={run restoreQueryPorts b with pc:=0}
    OriginalHeadTables D' lv R d F G c ∧ c.indices 181210=r ∧ c.indices 181211=l ∧
      Stored D' (c.indices 120004) (c.indices 181212) (c.indices 17) (c.indices 181213) (c.indices 120002) (c.indices 120003) c ∧
      Live p.n r l (c.indices 120004) (c.indices 181212) (c.indices 17) (c.indices 181213) (c.indices 113707) (c.indices 120002) (c.indices 120003) (c.indices 31) ∧
      vectorWords p.n c.memory (c.indices 113707)=z ∧ c.indices 113707=b.indices 96081 ∧ (∀x,c.memory x=b.memory x) ∧
      Function.Injective z ∧ (∀i,‖z i-D'.μ i‖≤D'.H⁻¹^(60*p.n)) ∧ ∀i j,z i≠D'.eigenvals j:=by
  intro z c
  obtain ⟨route,halt,core,query,mem,_,restore⟩:=restore_query_ports b pc
  have old:Prefix (a.indices 31) a c:=fun x hx=>(congrFun mem x).trans (pre x hx)
  have same(k:ℕ)(keep:k∈sourceQueryPorts)(k17:k≠17)(k4:k≠4)(kz:k≠113707):c.indices k=a.indices k:=
    (restore k k4 k17 kz).trans (high k keep)
  have cL:c.indices 120004=a.indices 120004:=same _ (by decide) (by decide) (by decide) (by decide)
  have cQ:c.indices 181212=a.indices 181212:=same _ (by decide) (by decide) (by decide) (by decide)
  have cS:c.indices 181213=a.indices 181213:=same _ (by decide) (by decide) (by decide) (by decide)
  have cX:c.indices 120002=a.indices 120002:=same _ (by decide) (by decide) (by decide) (by decide)
  have cW:c.indices 120003=a.indices 120003:=same _ (by decide) (by decide) (by decide) (by decide)
  have cF:c.indices 17=a.indices 187610:=core.trans (high _ (by decide))
  have fr:c.indices 31=b.indices 31:=restore 31 (by decide) (by decide) (by decide)
  have cZ:c.indices 113707=b.indices 96081:=query
  obtain ⟨mu,qs,fs,ss,xs,ws⟩:=source
  have words:Stored D' (c.indices 120004) (c.indices 181212) (c.indices 17) (c.indices 181213) (c.indices 120002) (c.indices 120003) c:=by
    rw [cL,cQ,cF,cS,cX,cW]
    exact ⟨(nodeVector_prefix _ _ _ _ _ old live.nodes).trans (stored.nodes.trans mu.symm),
      (rawMatrix_prefix _ _ _ _ _ _ old live.q).trans (stored.q.trans qs.symm),(rawMatrix_prefix _ _ _ _ _ _ old live.f).trans (stored.f.trans fs.symm),
      (rawMatrix_prefix _ _ _ _ _ _ old live.leftFactor).trans (stored.leftFactor.trans ss.symm),
      (rawMatrix_prefix _ _ _ _ _ _ old live.x).trans (stored.x.trans xs.symm),(rawMatrix_prefix _ _ _ _ _ _ old live.w).trans (stored.w.trans ws.symm)⟩
  have spans:Live p.n r l (c.indices 120004) (c.indices 181212) (c.indices 17) (c.indices 181213) (c.indices 113707) (c.indices 120002) (c.indices 120003) (c.indices 31):=by
    rw [cL,cQ,cF,cS,cX,cW,cZ,fr];exact ⟨live.nodes.trans room,live.q.trans room,live.f.trans room,live.leftFactor.trans room,span,live.x.trans room,live.w.trans room⟩
  have nodes:vectorWords p.n c.memory (c.indices 113707)=z:=by rw [cZ];change vectorWords p.n (run restoreQueryPorts b).memory _=_;rw [mem]
  have gr:a.indices 31≤c.indices 31:=room.trans_eq fr.symm
  have frame(i:ℕ)(hi:i∈persistentHeadPorts):c.indices i=a.indices i:=by
    have large:=cache_port_high hi
    have queryNe:i≠113707:=by simp only [persistentHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at hi;omega
    exact (restore i (by omega) (by omega) queryNe).trans (geo i hi)
  have initial:ReferenceHeadView lv D.X₀ D.W₀ D.eigenvals R d F a:=⟨orig.dim,orig.cut,orig.bank,orig.source⟩
  have frozen:=initial.move gr old frame
  have nr:c.indices 181210=r:=(same _ (by decide) (by decide) (by decide) (by decide)).trans r0
  have nl:c.indices 181211=l:=(same _ (by decide) (by decide) (by decide) (by decide)).trans l0
  have raw:NLARootBatch.ReferenceTransport.NumeratorInputs D' G c:=⟨nr,nl,cQ ▸ orig.numer.right_span,cS ▸ orig.numer.left_span,words.q,words.leftFactor⟩
  have src:=frozen.source
  rw [←xs,←ws,←mu] at src
  obtain ⟨cl,inj,apart,_⟩:=growing_query_geometry D' z fine
  exact ⟨⟨frozen.dim,frozen.cut,frozen.banks,src,raw,orig.bound.trans gr⟩,nr,nl,words,spans,nodes,cZ,congrFun mem,inj,cl,apart⟩
end NLARootBatch.Log.Pack
end
