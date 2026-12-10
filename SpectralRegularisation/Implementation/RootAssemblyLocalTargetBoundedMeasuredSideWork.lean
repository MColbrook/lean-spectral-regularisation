module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetObservedRowsForEmbeddingWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetBoundedAtlasFieldsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetExecutedQuerySpaceWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetMeasuredAtlasMatrixWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetPublicationPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3200000
namespace NLARootBatch.LocalTarget
open Matrix DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLAResolventTrueVectors NLARootGeneralCandidate
 NLARootBatch.Packed NLARootBatch.Gather NLARootBatch.ExactHead NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision
 NLARootBatch.PrecisionGroups NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector NLARootBatch.OccupiedGroups
 NLARootBatch.MomentConstruction NLARootBatch.MomentEmbed NLAFFTClientCauchyDenseCanonicalData NLAResolventVectorAccuracy
 NLARootMixedQR NLALocalIterationMixedMomentExecutionData
open NLARootBatch.TriangularPreparation NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator
def boundedAtlasAndLocalBanks(side:Bool):=sequenceProgram (boundedAtlasKeepingQueryData side) (allOriginalTargets side)
theorem bounded_measured_side {p:Parameters}{r l k j τ M start bound floor:ℕ}{A base:CMatrix p.n}{ref ready chosen origin a:MachineState}
    (obs:RoundObservation p A base j ref ready chosen)(flag:chosen.indices 114016=2)
    (D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)(X:D.X₀=physicalX p.n ref)(W:D.W₀=physicalW p.n ref)
    (values:D.eigenvals=physicalValues p.n ref)(near:∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))(radB:‖D.B‖≤3/2)
    (side:Bool)(Q:CMatrix p.n)(R:Bool→CMatrix p.n)(pc:a.pc=0)(dim:a.indices 180000=p.n)
    (nodes:a.indices 113707+2*p.n≤a.indices 31)(zn:∀i:Fin p.n,NLAPolynomialDegree.readComplex a.memory (a.indices 113707) i.val=z i)
    (ranks:max (a.indices 187430) (a.indices 187440)=M)(positive:1≤M):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let d:=highCount (orderedLevel lv) τ
    let N:=p.n-d
    let x:=fun i:Fin N=>sortedPoles D lv side (lowSortedIndex d i)
    let T:=τ+14
    let s:=taylorDepth τ p.n
    let m:=queryWidth T M s
    let prec:=momentPrecision τ p.n
    let natR:=extendR (R side)
    QRPrefix le_rfl (fun i=>observedSource side (physicalX p.n ref) (physicalW p.n ref) (sortedPermutation lv i))
      (fun i=>2^orderedLevel lv i) Q (R side) → LowStoredAt D lv side d z pick k origin a →
    QuerySource x T start bound a → StoredAtlasWindows prec T floor (a.indices (gramDirectoryPort side)) (a.indices 31) x natR a.memory →
    a.indices 190379=s → a.indices 187462=N → a.indices 187463=momentPackingBits p.n prec →
    a.registers 187464=groupMesh (momentPackingBits p.n prec) → a.registers 187465=(groupMantissa (momentPackingBits p.n prec):ℝ) →
    a.registers 187466=((2^(26*momentPackingBits p.n prec):ℕ):ℝ) →
    IntegerGramBank p.n d prec natR (a.indices (mantissaPort side)) a →
    a.indices (headPort side)+p.n≤a.indices 31 →
    (∀i:Fin p.n,a.memory (a.indices (leasedSlot side)+i.val)=selectedHeadValue D z pick lv R (high_count_le (orderedLevel lv) τ) side i) →
    ∃t f,execute (boundedAtlasAndLocalBanks side) t a=some f ∧ Halted (boundedAtlasAndLocalBanks side) f ∧
      t≤sourceAtlasPrice T p.n N k s (a.indices 31) prec+159+2029*p.n*m^2 ∧ f.indices 31≤a.indices 31+26*(atlasWorkUnits T N (k*s))^2+targetStorageAdded p.n T m ∧
      (∀j,j∈[190520,190523] → f.indices j=a.indices j) ∧
      TailSpans side p.n m f ∧ (∀i:Fin p.n,squaredNormEstimate (headAndTail side m i.val f) (actualTargetNorm D (z i) (pick.rc i) (pick.lr i) side)) ∧
      f.indices 187500=m ∧ f.indices 187515=p.n ∧ a.indices 31≤f.indices 31 ∧ (∀y,y<a.indices 31 → f.memory y=a.memory y) ∧
      (∀j,j∈activeSourcePorts → j∈publicationTargetPorts side → f.indices j=a.indices j) ∧
      (∀j,j∈querySweepCarry → j∈publicationTargetPorts side → f.indices j=a.indices j) ∧ f.registers 106180=a.registers 106180 ∧
      (∀j,j∈[187464,187465,187466] → f.registers j=a.registers j):=by
  intro lv d N x T s m prec natR qr low hier windows order narrow bits mesh shift radix ib head hval
  obtain ⟨_,nod,rad,sep,apart⟩:=observed_query_inputs obs flag D z pick values near radB side low dim nodes zn
  have npos:1≤p.n:=by have:=p.order;omega
  obtain ⟨u,b,first,hb,price,cap,ds,wid,live,below,keep,geo,lowB,ports,amp,ord,backup,acc⟩:=
    bounded_atlas_keeping_query_data side D z pick lv natR a pc low hier windows order narrow bits mesh shift radix ib npos sep rad
  let c:MachineState:={b with pc:=0}
  have before:a.indices 31≤c.indices 31:=below.trans ((Nat.le_add_right _ _).trans live)
  have ss:LowStoredAt D lv side d z pick k origin c:=lowB.transport le_rfl (fun _ _=>rfl) (fun _ _=>rfl)
  have geom:QuerySource x T start (c.indices 31) c:=geo.move le_rfl (fun _ _=>rfl) (fun _ _=>rfl)
  have nPtr:c.indices 113707=a.indices 113707:=ports _ (by decide)
  have orderN:c.indices 180000=p.n:=(ports _ (by decide)).trans dim
  have nodeRoom:c.indices 113707+2*p.n≤c.indices 31:=by rw [nPtr];exact nodes.trans before
  have nodeWords(i:Fin p.n):NLAPolynomialDegree.readComplex c.memory (c.indices 113707) i.val=z i:=by
    rw [nPtr];exact (NLARootBatch.MomentEmbed.read_before keep (by have:=i.isLt;omega)).trans (zn i)
  have Mbound:max (c.indices 187430) (c.indices 187440)=M:=by
    change max (b.indices 187430) (b.indices 187440)=M;rw [ports _ (by decide : 187430∈activeSourcePorts),ports _ (by decide : 187440∈activeSourcePorts)];exact ranks
  have headEq:c.indices (headPort side)=a.indices (headPort side):=ports _ (by cases side <;>decide)
  have headEq':c.indices (leasedSlot side)=a.indices (leasedSlot side):=ports _ (by cases side <;>decide)
  have hc:c.indices (headPort side)+p.n≤c.indices 31:=by rw [headEq];exact head.trans before
  have leased(i:Fin p.n):c.memory (c.indices (leasedSlot side)+i.val)=selectedHeadValue D z pick lv R (high_count_le (orderedLevel lv) τ) side i:=by
    have hh:leasedSlot side=headPort side:=by cases side <;>rfl
    have boundHead:a.indices (leasedSlot side)+i.val<a.indices 31:=by rw [hh];have:=i.isLt;omega
    rw [headEq'];exact (keep _ boundHead).trans (hval i)
  let off:=lowSlotBase side+1
  have matrix:rawMatrix c.memory (c.indices off) N k=rawMatrix a.memory (a.indices off) N k:=
    live_raw_matrix a c off (ports _ (by cases side <;>decide)) low.read.2.2.1 (fun _ h=>keep _ h)
  have scalar(t:Fin p.n):‖orientedNodes side z t‖≤2:=by cases side <;>simpa [orientedNodes] using nod t
  have da:c.indices (atlasStridePort side)=(T+1)*N*(k*s)+N+1:=by cases side <;>exact ds
  have wa:c.indices (if side then 192135 else 192132)=(T+1)*N*(k*s):=by cases side <;>exact wid
  obtain ⟨v,f,op,hf,fee,sp,cost,w,sz,grow,pre,ix,re⟩:=
    observed_rows_for_embedding obs flag D z pick X W values near radB side Q R rfl orderN nodeRoom nodeWords Mbound positive qr ss geom ord rfl da wa live hc leased (by
      intro t i j ai aj
      have eq:=acc (orientedNodes side z t) (scalar t) i j ai aj
      rw [actual_tail_matrix] at eq
      change ‖i.entry b.memory (b.indices (NLARootBatch.MomentGeometry.atlasBasePort side)) _ _ j-gramVectorPair _ (i.vector x (rawMatrix c.memory (c.indices off) N k)) (j.vector x (rawMatrix c.memory (c.indices off) N k))‖≤_
      rw [matrix];exact eq)
  obtain ⟨allSrc,measNodes,measR,measSep,measApart⟩:=observed_query_inputs obs flag D z pick values near radB side ss orderN nodeRoom nodeWords
  have allocated:=executed_original_target_space c rfl geom allSrc Mbound ord rfl da wa live measNodes measR measSep measApart v f op hf
  have boundEnd:f.indices 31≤a.indices 31+26*(atlasWorkUnits T N (k*s))^2+targetStorageAdded p.n T m:=
    allocated.trans (Nat.add_le_add_right cap _)
  have oldDirs:∀j∈[190520,190523],f.indices j=a.indices j:=by
    have facts:∀j∈[190520,190523],sideAllocationKept side j ∧ traversalIndex side j ∧ j∈boundedSweepCarry:=by cases side <;>decide +kernel
    intro j h
    exact (ix j (facts j h).1 (facts j h).2.1).trans (backup j (facts j h).2.2).1
  have retained(j:ℕ)(h:j∈publicationTargetPorts side):f.indices j=c.indices j:=ix j (publication_query_ports side j h).1 (publication_query_ports side j h).2
  have rr:f.registers 106180=c.registers 106180:=re _ (permanent_query_reals _ (by decide))
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ first hb op,halted_sequence _ _ _ hf,
    by change u+1+v≤_;dsimp only [T,N,s,m,prec] at *;omega,
    boundEnd,oldDirs,by rcases sp with ⟨s0,s1,s2⟩;exact ⟨s0,s1,s2⟩,cost,w,sz,before.trans grow,
    fun y small=>(pre y (small.trans_le before)).trans (keep y small),fun j h ok=>(retained j ok).trans (ports j h),
    fun j h ok=>(retained j ok).trans (backup j (by simp only [boundedSweepCarry,querySweepCarry,List.mem_cons,List.not_mem_nil,or_false] at h ⊢;tauto)).1,rr.trans amp,fun j h=>(re _ (permanent_query_reals _ (by simp only [List.mem_cons] at h ⊢;tauto))).trans (backup j (by simp only [boundedSweepCarry,List.mem_cons] at h ⊢;tauto)).2⟩
end NLARootBatch.LocalTarget
end
