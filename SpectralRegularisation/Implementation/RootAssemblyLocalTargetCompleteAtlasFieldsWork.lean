module

public import SpectralRegularisation.Implementation.RootBatchReferencePublishCurrentAtlasWork
public import SpectralRegularisation.Implementation.RootBatchPaidRegisterListWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSideQueryContextWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2300000
namespace NLARootBatch.MomentGeometry
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
 NLARootBatch.MomentConstruction NLARootBatch.LocalTarget NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups
 NLARootBatch.Packed NLARootGeneralCandidate NLARootBatch.Gather NLAResolventTrueVectors NLAFFTClientCauchyDenseCanonicalData NLARootBatch.LaneGuard
open scoped Matrix.Norms.L2Operator BigOperators
def querySweepCarry:List ℕ:=[190379,187464,187465,187466,194000,194001,194002,194003,194004,194005,194006,194007,194010,194011,194012,194013,194014,194015,194016,194017]
theorem query_sweep_carry_small(i:ℕ)(h:i∈querySweepCarry):i<220000:=by
  simp only [querySweepCarry,List.mem_cons,List.not_mem_nil,or_false] at h;omega
def atlasKeepingQueryData(side:Bool):=protect (publishCurrentAtlas side) querySweepCarry
theorem atlas_keeping_query_data {n d p floor τ start k s r l live:ℕ}{origin:MachineState}
    (side:Bool)(D:SourceData n r l)(z:Fin n→ℂ)(pick:Selected D z)(lv:Fin n→ℕ)(R:ℕ→ℕ→ℂ)(a:MachineState)(pc:a.pc=0):
    let T:=τ+14
    let N:=n-d
    let x:=fun i:Fin N=>sourcePole side D (sortedPermutation lv (lowSortedIndex d i))
    let U:=rawMatrix a.memory (a.indices (lowSlotBase side+1)) N k
    let W:=(T+1)*N*(k*s)
    let dim:=W+N+1
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    LowStoredAt D lv side d z pick k origin a → QuerySource x T start live a →
    StoredAtlasWindows p T floor (a.indices (gramDirectoryPort side)) (a.indices 31) x R a.memory →
    a.indices 190379=s → a.indices 187462=N → a.indices 187463=momentPackingBits n p →
    a.registers 187464=groupMesh (momentPackingBits n p) → a.registers 187465=(groupMantissa (momentPackingBits n p):ℝ) →
    a.registers 187466=((2^(26*momentPackingBits n p):ℕ):ℝ) →
    IntegerGramBank n d p R (a.indices (mantissaPort side)) a → 1≤n →
    (∀i j:Fin N,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖) → (∀i,‖x i‖≤2) →
    ∃t f,execute (atlasKeepingQueryData side) t a=some f ∧ Halted (atlasKeepingQueryData side) f ∧
      t≤sourceAtlasPrice T n N k s (a.indices 31) p+140 ∧
      f.indices (atlasDimensionPort side)=dim ∧ f.indices (atlasSingletonPort side)=W ∧
      f.indices (atlasBasePort side)+2*dim^2≤f.indices 31 ∧ a.indices 31≤f.indices (atlasBasePort side) ∧
      (∀y,y<a.indices 31 → f.memory y=a.memory y) ∧ QuerySource x T start (f.indices 31) f ∧
      LowStoredAt D lv side d z pick k origin f ∧ (∀i∈activeSourcePorts,f.indices i=a.indices i) ∧
      f.registers 106180=a.registers 106180 ∧ f.indices 190379=s ∧
      (∀i∈querySweepCarry,f.indices i=a.indices i ∧ f.registers i=a.registers i) ∧
      ∀pt:ℂ,‖pt‖≤2 → ∀i j:ActiveAtlasTerm N k s T,i.active x pt → j.active x pt →
        ‖i.entry f.memory (f.indices (atlasBasePort side)) dim W j-gramVectorPair G (i.vector x U) (j.vector x U)‖≤128*(N:ℝ)^2*((2:ℝ)^p)⁻¹:=by
  intro T N x U W dim G low geo windows order narrow bits mesh shift radix bank np sep rad
  obtain ⟨u,b,run,hb,fee,bd,bw,room,grow,keep,hier,lowB,sources,real,entries⟩:=publish_current_atlas side D z pick lv R a pc low geo windows order narrow bits mesh shift radix bank np sep rad
  have rst:({a with pc:=0}:MachineState)=a:=by cases a;simpa using pc.symm
  obtain ⟨f,op,hf,em,ix,re⟩:=protect_many (s:=a) (by rwa [rst]) hb querySweepCarry query_sweep_carry_small
  rw [rst] at op
  have preserve(j:ℕ)(small:j<220000)(away:j∉querySweepCarry):f.indices j=b.indices j:=by simpa [away] using ix j small
  have backup(j:ℕ)(hit:j∈querySweepCarry):f.indices j=a.indices j ∧ f.registers j=a.registers j:=by
    exact ⟨by simpa [hit] using ix j (query_sweep_carry_small j hit),by simpa [hit] using re j (query_sweep_carry_small j hit)⟩
  have top:f.indices 31=b.indices 31:=preserve _ (by decide) (by decide)
  have port:f.indices (atlasBasePort side)=b.indices (atlasBasePort side):=preserve _ (by cases side <;>decide) (by cases side <;>decide)
  have hport:∀j∈activeSourcePorts,f.indices j=b.indices j:=by
    have facts:∀j∈activeSourcePorts,j<220000 ∧ j∉querySweepCarry:=by decide +kernel
    exact fun j hit=>preserve j (facts j hit).1 (facts j hit).2
  have source:LowStoredAt D lv side d z pick k origin f:=lowB.transport top.ge (fun y _=>congrFun em y) (by
    intro j le;apply hport;interval_cases j <;>cases side <;>decide)
  have qo:QuerySource x T start live f:=hier.move (top.symm ▸ hier.present) (fun y _=>congrFun em y) (by
    have facts:∀j∈sourceGeometryPorts,j<220000 ∧ j∉querySweepCarry:=by decide +kernel
    exact fun j hit=>preserve j (facts j hit).1 (facts j hit).2)
  have expand:QuerySource x T start (f.indices 31) f:=
    ⟨le_rfl,qo.dimension,qo.maxDepth,qo.stride,qo.startAddr,qo.depth,qo.leaves,fun h fit=>(qo.levelRoom h fit).trans qo.present,
      qo.stored,qo.pathRoom.trans qo.present,qo.paths,qo.ordRoom.trans qo.present,qo.ordinals⟩
  have rr:f.registers 106180=b.registers 106180:=by simpa [show 106180∉querySweepCarry by decide] using re 106180 (by decide)
  refine ⟨_,f,op,hf,by change u+140≤_;dsimp only [T,N] at *;omega,
    (preserve _ (by cases side <;>decide) (by cases side <;>decide)).trans bd,
    (preserve _ (by cases side <;>decide) (by cases side <;>decide)).trans bw,
    by rw [port,top];exact room,by rw [port];exact grow,fun y small=>(congrFun em y).trans (keep y small),expand,source,
    fun j hit=>(hport j hit).trans (sources j hit),rr.trans real,
    (backup _ (by decide)).1.trans order,backup,?_⟩
  intro pt radius i j li lj
  rw [em,port];exact entries pt radius i j li lj
end NLARootBatch.MomentGeometry
end
