module

public import SpectralRegularisation.Implementation.RootAssemblyMomentBothOriginalBanksWork
public import SpectralRegularisation.Implementation.RootAssemblyRObservedDirectoryStorageWork
public import SpectralRegularisation.Implementation.RootAssemblyQGroupWriteTransportWork
public import SpectralRegularisation.Implementation.RootBatchReferencePricedOriginalSourcesWork
public import SpectralRegularisation.Implementation.RootAssemblyActualFourGroupSweepsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceGroupProxyFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000
namespace NLARootBatch.FinalQ
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferencePrecisionMachine NLARootBatch.ReferenceTransport
  NLARootBatch.PrecisionGroups NLARootBatch.Packed NLARootRecurrentSelector NLAIndividualReferenceSelector
  NLABalancedRecoveryStageSequence NLARootMixedQR NLARootBatch.TriangularPreparation NLARootBatch.OccupiedGroups
  NLAResolventTrueVectors NLARootBatch.GroupDriver
open scoped Matrix.Norms.L2Operator InnerProduct

/-- From an actual flag-two checkpoint and its two previously saved original
numerators, populate all right/left R and thin group records and retain the two
real final-Q slots, the original proxy and the reference matrix. -/
theorem original_reusable_moment_banks {p:Parameters} {A base:CMatrix p.n} {j v r l G:ℕ} {s ready selected:MachineState}
    (obs:RoundObservation p A base j s ready selected) (controls:RoundControls p s)
    (scan:execute secondSelector v {s with pc:=0}=some selected) (done:Halted secondSelector selected)
    (flag:selected.indices 114016=2) (D:SourceData p.n r l)
    (mx:D.X₀=physicalX p.n s) (mw:D.W₀=physicalW p.n s) (mp:D.eigenvals=physicalValues p.n s)
    (num:NumeratorInputs D G s) (words:G≤s.indices 31):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel levels
    let bits:=fun i=>2^lev i
    let x:=fun side i=>observedSource side (physicalX p.n s) (physicalW p.n s) (sortedPermutation levels i)
    ∃ (t:ℕ) (f:MachineState) (Q R U V:CMatrix p.n) (q:Bool→ℕ→ℕ) (raw:Bool→ℕ→ℕ→ℂ),
      execute actualBatchGroupSources t {selected with pc:=0}=some f ∧ Halted actualBatchGroupSources f ∧
      t≤161625000*p.n^2*p.L+140*(p.n+1)^2+sideCost p.n p.L r+sideCost p.n p.L l+19 ∧
      QRPrefix le_rfl (x false) bits Q R ∧ QRPrefix le_rfl (x true) bits U V ∧
      (∀ side (g:Fin (groupCount lev)),cachedR lev (extendR (if side then V else R)) g (f.indices 183049)
        (f.indices 31) (f.indices (descriptorArenaPort side)) f.memory ∧
        OriginalReadableThin side D levels (f.indices (descriptorArenaPort side)+21*g.val) (runStart lev g)
          (groupSize lev g) (2^groupLevel lev g) (f.indices 183049) (f.indices 31) f.memory) ∧
      (∀ side,FinalQRecord p.n (finalBits p.n) (tailAddress side f) (f.indices 183049) f.memory (q side)
        (fun b i j=>complexPlane b (raw side i j))) ∧
      (∀ side,finalBasisMatrix p.n (fun b i j=>complexPlane b (raw side i j))=if side then U else Q) ∧
      (∀ side,∀ k,7≤k → q side k=0) ∧ f.indices 180012=groupCount lev ∧ f.indices 178100=p.n ∧
      SourceView p.n levels D.X₀ D.W₀ D.eigenvals (f.indices 180013) f ∧ NumeratorInputs D G f ∧
      physicalE p.n f=physicalE p.n s ∧ physicalB p.n f=physicalB p.n s ∧
      f.indices 118000=s.indices 118000 ∧ f.indices 120001=s.indices 120001 ∧
      s.indices 31≤f.indices 183040 ∧ f.indices 183041=f.indices 183040+21*(f.indices 180012+1) ∧
      f.indices 180013+5*p.n≤f.indices 183040 ∧ f.indices 183049≤f.indices 31 ∧ f.indices 183040≤f.indices 31 ∧
      (∀ side:Bool,f.indices (if side then 178111 else 178241)+2*(p.n*p.n)≤f.indices 183040 ∧
        (∀ i<p.n,∀ j<p.n,NLAPolynomialDegree.readComplex f.memory (f.indices (if side then 178111 else 178241)) (j*p.n+i)
          =extendR (if side then V else R) i j) ∧ (∀ i<p.n,∀ j<p.n,‖extendR (if side then V else R) i j‖≤4)) ∧
      (∀ h,StoredRun lev (f.indices 180013) h f.memory) ∧ f.indices 180000=p.n ∧
      (∀ side, f.indices (rowMajorRPort side)+2*(p.n*p.n)≤f.indices 31 ∧
        (∀ i<p.n,∀ j<p.n,NLAPolynomialDegree.readComplex f.memory (f.indices (rowMajorRPort side)) (i*p.n+j)=extendR (if side then V else R) i j) ∧
        (∀ i<p.n,∀ j<p.n,‖extendR (if side then V else R) i j‖≤4)) ∧
      (∀ y,y<s.indices 31 → f.memory y=s.memory y) ∧ (∀side,tailAddress side f+21≤f.indices 183049) ∧
      (∀side b:Bool,f.indices 183040+42*(f.indices 180012+1)≤q side (if b then 4 else 3) ∧ f.indices 183040+42*(f.indices 180012+1)≤q side (if b then 6 else 5)) := by
  intro levels lev bits x
  obtain ⟨u,a,Q,R,U,V,q,raw,first,ha,price,qr,ul,checks,records,basis,unused,count,dim0,dim,split,metaLow,
    initLow,fresh,before,keep,banks,src⟩:=both_r_directory_and_original_banks obs controls scan done flag
  let a0:MachineState:={a with pc:=0}
  have dir(side:Bool):RDirectoryReady lev side (extendR (if side then V else R)) a0:=by
    have h:=checks side
    exact ⟨h.positive,h.dimension,h.rowsStored,h.rows,h.width,h.live,h.budget,h.input,h.bound,h.floorLive,h.recordLow,h.metadataLow,h.arrayLow⟩
  have numA:NumeratorInputs D G a0:=by
    apply num.transport (g:=a0) (fun y hy=>before y (hy.trans_le words))
    intro k hk
    apply keep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> decide
  have view:SourceView p.n levels D.X₀ D.W₀ D.eigenvals (a.indices 180013) a0:=by
    rw [mx,mw,mp];exact src.transport src.live (fun _ _=>rfl) (fun _ _=>rfl)
  have number:a.indices 180012=groupCount lev:=count
  have arena:a.indices 183041=a.indices 183040+21*(groupCount lev+1):=by rw [split,number]
  have safeMeta:a.indices 180013≤a.indices 183040:=by omega
  obtain ⟨w,g,second,hg,wCost,grows,cache,frame⟩:=priced_original_group_sources obs flag D mw
    (fun side=>extendR (if side then V else R)) a0 rfl dim count safeMeta (words.trans initLow) (by change a.indices 183040+21*groupCount lev≤a.indices 183041;omega) view numA dir
  have ports:=all_group_sources_keep_ports second
  have floor:g.indices 183049=a.indices 183049:=ports 183049 (by decide)
  have nport:g.indices 180012=a.indices 180012:=ports 180012 (by decide)
  have mport:g.indices 180013=a.indices 180013:=ports 180013 (by decide)
  have sp(side:Bool):g.indices (descriptorArenaPort side)=a.indices (descriptorArenaPort side):=by cases side <;> exact ports _ (by decide)
  have old(y:ℕ)(hy:y<a.indices 31)(clear:∀ side:Bool,y<a.indices (descriptorArenaPort side) ∨ a.indices (descriptorArenaPort side)+21*groupCount lev≤y):
      g.memory y=a.memory y:=frame y hy (fun side=>by cases side;exact clear false;exact clear true)
  have below (y:ℕ)(hy:y<a.indices 183040):g.memory y=a.memory y:=by
    apply old y
    · have rh:=(checks false).recordLow;have live:=(checks false).floorLive
      change a.indices 183040+_≤_ at rh;omega
    · intro side;left;cases side
      · exact hy
      · change y<a.indices 183041;omega
  have lowMem(y:ℕ)(hy:y<s.indices 31):g.memory y=s.memory y:=(below y (hy.trans_le initLow)).trans (before y hy)
  have last(side:Bool):FinalQRecord p.n (finalBits p.n) (tailAddress side g) (g.indices 183049) g.memory (q side)
      (fun b i j=>complexPlane b (raw side i j)):=by
    have addr:tailAddress side g=tailAddress side a:=by unfold tailAddress;rw [sp,nport]
    rw [addr,floor]
    apply group_writes_preserve_q side _ (checks side).floorLive number arena (records side) _ _ old
    · unfold tailAddress;rw [number];have h:=(checks side).recordLow
      change a.indices (descriptorArenaPort side)+21*(groupCount lev+1)≤_ at h;omega
    · intro b;have lim:=fresh side b;rw [number] at lim;exact lim
  have finalCache(side:Bool)(h:Fin (groupCount lev)):=cache side h
  have originalBanks(side:Bool):g.indices (if side then 178111 else 178241)+2*(p.n*p.n)≤g.indices 183040 ∧
      (∀ i<p.n,∀ j<p.n,NLAPolynomialDegree.readComplex g.memory (g.indices (if side then 178111 else 178241)) (j*p.n+i)
        =extendR (if side then V else R) i j) ∧ (∀ i<p.n,∀ j<p.n,‖extendR (if side then V else R) i j‖≤4):=by
    have addr:g.indices (if side then 178111 else 178241)=a.indices (if side then 178111 else 178241):=by
      cases side <;>exact ports _ (by decide)
    have a0p:g.indices 183040=a.indices 183040:=ports _ (by decide)
    rw [addr,a0p]
    have room:=(banks side).1
    refine ⟨room,?_,(checks side).bound⟩
    intro i hi j hj
    have edge:=Nat.mul_le_mul_right p.n hj;rw [Nat.succ_mul] at edge
    exact (NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ below
      (show a.indices (if side then 178111 else 178241)+2*(j*p.n+i)+2≤a.indices 183040 by omega)).trans
      ((banks side).2 i hi j hj)
  have dirWords (j:Fin (groupCount lev)):StoredRun lev (g.indices 180013) j g.memory:=by
    rw [mport]
    obtain ⟨w0,w1,w2,w3,w4⟩:=(checks false).rowsStored j
    have jb:j.val<groupCount lev:=j.isLt
    have guard: a.indices 180013+5*groupCount lev≤a.indices 183040:=(checks false).metadataLow
    exact ⟨(below _ (by omega)).trans w0,(below _ (by omega)).trans w1,(below _ (by omega)).trans w2,
      (below _ (by omega)).trans w3,(below _ (by omega)).trans w4⟩
  have storedR (side:Bool):
      g.indices (rowMajorRPort side)+2*(p.n*p.n)≤g.indices 31 ∧
      (∀ i<p.n,∀ j<p.n,NLAPolynomialDegree.readComplex g.memory (g.indices (rowMajorRPort side)) (i*p.n+j)=extendR (if side then V else R) i j) ∧
      (∀ i<p.n,∀ j<p.n,‖extendR (if side then V else R) i j‖≤4):=by
    let h:=checks side
    have rp:g.indices (rowMajorRPort side)=a.indices (rowMajorRPort side):=by cases side <;>exact ports _ (by decide)
    rw [rp]
    refine ⟨h.live.trans grows,?_,h.bound⟩
    intro i hi j hj
    have row:=Nat.mul_le_mul_right p.n hi;rw [Nat.succ_mul] at row
    have span:=h.live
    have above:=h.arrayLow
    have words (c:ℕ)(hc:c<2):g.memory (a.indices (rowMajorRPort side)+2*(i*p.n+j)+c)=a.memory (a.indices (rowMajorRPort side)+2*(i*p.n+j)+c):=by
      apply old _ (by omega)
      intro bank;right
      have room:=(checks bank).recordLow;omega
    rw [NLARootBatch.ReferenceTransport.pair_preserved _ _ _ _ (by simpa using words 0 (by decide)) (words 1 (by decide))]
    exact h.input i hi j hj
  have originalDim:g.indices 180000=p.n:=(execute_keeps_index _ _ _ _ _
    (by unfold programKeepsIndex;decide +kernel) second).trans dim0
  let f:=relocateState actualBatchPreparedR.length g
  have finalView:SourceView p.n levels D.X₀ D.W₀ D.eigenvals (f.indices 180013) f:=by
    change SourceView _ _ _ _ _ (g.indices 180013) f;rw [mport]
    apply view.transport (g:=f)
    · exact view.live.trans grows
    · intro y hy;exact below y (hy.trans_le safeMeta)
    · intro k hk;apply ports
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl <;> decide
  have lastNum:NumeratorInputs D G f:=by
    apply numA.transport (g:=f)
    · intro y hy;exact below y (hy.trans_le (words.trans initLow))
    · intro k hk;apply ports
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl <;> decide
  have proxy:=all_group_sources_keep_proxy second
  have ep:f.indices 118000=s.indices 118000:=proxy.1.trans (keep 118000 (by decide))
  have bp:f.indices 120001=s.indices 120001:=proxy.2.trans (keep 120001 (by decide))
  refine ⟨_,f,Q,R,U,V,q,raw,execute_sequence _ _ _ _ _ _ _ first ha second,halted_sequence _ _ _ hg,?_,
    qr,ul,?_,last,basis,unused,nport.trans number,(ports _ (by decide)).trans dim,finalView,lastNum,?_,?_,ep,bp,?_,?_,?_,?_,?_,originalBanks,dirWords,originalDim,storedR,lowMem,?_,?_⟩
  · change u+1+w≤_;nlinarith only [price,wCost]
  · intro side h
    have h':=finalCache side h
    change cachedR _ _ _ (g.indices 183049) (g.indices 31) (g.indices (descriptorArenaPort side)) g.memory ∧
      OriginalReadableThin side D levels (g.indices (descriptorArenaPort side)+21*h.val) _ _ _ (g.indices 183049) (g.indices 31) g.memory
    rw [sp,floor];cases side
    · exact h'
    · exact h'
  · unfold physicalE;rw [ep]
    exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ lowMem obs.live.proxy
  · unfold physicalB;rw [bp]
    exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ lowMem obs.live.current
  · change s.indices 31≤g.indices 183040
    have ptr:g.indices 183040=a.indices 183040:=ports 183040 (by decide)
    rw [ptr];exact initLow
  · change g.indices 183041=g.indices 183040+21*(g.indices 180012+1)
    have lp:g.indices 183041=a.indices 183041:=ports 183041 (by decide)
    have rp:g.indices 183040=a.indices 183040:=ports 183040 (by decide)
    rw [lp,rp,nport];exact split
  · change g.indices 180013+5*p.n≤g.indices 183040
    have rp:g.indices 183040=a.indices 183040:=ports 183040 (by decide)
    rw [mport,rp];exact metaLow
  · change g.indices 183049≤g.indices 31
    rw [floor];exact (checks true).floorLive.trans grows
  · change g.indices 183040≤g.indices 31
    have rp:g.indices 183040=a.indices 183040:=ports _ (by decide)
    rw [rp];apply le_trans _ grows
    change a.indices 183040≤a.indices 31
    have lo:=(checks false).recordLow;have hi:=(checks false).floorLive
    change a.indices 183040+_≤a.indices 183049 at lo;omega
  · intro side
    change tailAddress side g+21≤g.indices 183049
    unfold tailAddress;rw [sp,nport,floor,number]
    have bound:a.indices (descriptorArenaPort side)+21*(groupCount lev+1)≤a.indices 183049:=(checks side).recordLow
    omega
  · intro side b
    change g.indices 183040+42*(g.indices 180012+1)≤_ ∧ g.indices 183040+42*(g.indices 180012+1)≤_
    rw [ports 183040 (by decide),nport];exact fresh side b
end NLARootBatch.FinalQ
end
