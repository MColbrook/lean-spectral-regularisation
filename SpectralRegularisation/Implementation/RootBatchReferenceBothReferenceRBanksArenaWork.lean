module

public import SpectralRegularisation.Implementation.RootAssemblyMomentBothOriginalBanksWork
public import SpectralRegularisation.Implementation.RootBatchReferencePublishedReferenceQArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyOriginalMomentLeftPointerWork
public import SpectralRegularisation.Implementation.RootAssemblyRDirectoriesFromBatchWork
public import SpectralRegularisation.Implementation.RootAssemblyQObservedStorageFloorWork
public import SpectralRegularisation.Implementation.RootAssemblyQAndFactorSourcePortsWork
public import SpectralRegularisation.Implementation.RootAssemblyBatchSelectorSourcePortsWork
public import SpectralRegularisation.Implementation.RootAssemblyQRealConsumerWork
public import SpectralRegularisation.Implementation.RootAssemblyRPreparedOrderWordWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000
namespace NLARootBatch.FinalQ
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferencePrecisionMachine NLARootBatch.ReferenceTransport
  NLARootBatch.PrecisionGroups NLARootBatch.Packed NLARootRecurrentSelector NLAIndividualReferenceSelector
  NLABalancedRecoveryStageSequence NLARootMixedQR NLARootBatch.TriangularPreparation NLARootBatch.OccupiedGroups
open scoped Matrix.Norms.L2Operator InnerProduct

theorem both_r_directory_and_original_banks_with_arena {p:Parameters} {A base:CMatrix p.n} {j v:ℕ} {s ready selected:MachineState}
    (obs:RoundObservation p A base j s ready selected) (controls:RoundControls p s)
    (scan:execute secondSelector v {s with pc:=0}=some selected) (done:Halted secondSelector selected)
    (flag:selected.indices 114016=2):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let bits:=fun i=>2^orderedLevel levels i
    let x:=fun side i=>observedSource side (physicalX p.n s) (physicalW p.n s) (sortedPermutation levels i)
    ∃ (t:ℕ) (f:MachineState) (Q R U V:CMatrix p.n) (q:Bool→ℕ→ℕ) (raw:Bool→ℕ→ℕ→ℂ),
      execute actualBatchPreparedR t {selected with pc:=0}=some f ∧ Halted actualBatchPreparedR f ∧
      t≤161025000*p.n^2*p.L+11+(140*(p.n+1)^2+4) ∧ f.indices 31≤selected.indices 31+400*(p.n+1)^3 ∧
      QRPrefix le_rfl (x false) bits Q R ∧ QRPrefix le_rfl (x true) bits U V ∧
      (∀ side,RDirectoryReady (orderedLevel levels) side (extendR (if side then V else R)) f) ∧
      (∀ side,FinalQRecord p.n (finalBits p.n) (tailAddress side f) (f.indices 183049) f.memory (q side)
        (fun b i j=>complexPlane b (raw side i j))) ∧
      (∀ side,finalBasisMatrix p.n (fun b i j=>complexPlane b (raw side i j))=if side then U else Q) ∧
      (∀ side,∀ k,7≤k → q side k=0) ∧ f.indices 180012=groupCount (orderedLevel levels) ∧
      f.indices 180000=p.n ∧ f.indices 178100=p.n ∧
      f.indices 183041=f.indices 183040+21*(f.indices 180012+1) ∧
      f.indices 180013+5*p.n≤f.indices 183040 ∧
      s.indices 31≤f.indices 183040 ∧
      (∀ side b:Bool,f.indices 183040+42*(f.indices 180012+1)≤q side (if b then 4 else 3) ∧
        f.indices 183040+42*(f.indices 180012+1)≤q side (if b then 6 else 5)) ∧
      (∀ y,y<s.indices 31 → f.memory y=s.memory y) ∧
      (∀ k,k∈NLARootBatch.Preservation.savedPorts → f.indices k=s.indices k) ∧
      (∀ side:Bool, f.indices (if side then 178111 else 178241)+2*(p.n*p.n)≤f.indices 183040 ∧
        ∀ i<p.n,∀ j<p.n, NLAPolynomialDegree.readComplex f.memory (f.indices (if side then 178111 else 178241))
          (j*p.n+i)=extendR (if side then V else R) i j) ∧
      SourceView p.n levels (physicalX p.n s) (physicalW p.n s) (physicalValues p.n s) (f.indices 180013) f := by
  intro levels bits x
  obtain ⟨u,a,z,Q,R,U,V,q,raw,first,ha,ct,initialArea,cq,cu,record,basis,unused,right,left,hea,old,keep,
    dim,cnt,view,rows,dir,qword,rword,dense,sp,rLive,rBound,vBound,fresh,sourceLow,originalWords⟩:=
    final_q_storage_from_observed_batch_with_arena obs controls scan done flag
  have pre:=before_r_from_factor_words right left hea old keep dim cnt rows dir rword dense rLive rBound vBound
  let a0:MachineState:={a with pc:=0}
  have pre0:BeforeObservedR (orderedLevel levels) (fun side=>if side then V else R) a0:=
    ⟨pre.positive,pre.dim,pre.count,pre.metadata,pre.records,pre.separate,pre.sourceLive,pre.source,pre.bound,pre.budget⟩
  obtain ⟨w,g,second,hg,checks,fin,floor,count,frame,ports,time⟩:=rows_ready_from_dense_banks pre0 rfl
  have port0:=ports 180012 (by decide) (by decide)
  have port1:=ports 180013 (by decide) (by decide)
  have port2:=ports 180000 (by decide) (by decide)
  have ptr:=keep 180013 (by decide) (by decide) (by decide)
  have metaPtr:g.indices 180013=z.indices 180013:=port1.trans ptr
  have oldBound:z.indices 31≤a.indices 31:=by omega
  have heap:g.indices 31=a.indices 31+4*p.n+4*(p.n*p.n):=fin
  have liveSource:z.indices 180013≤g.indices 31:=by omega
  have viewG:SourceView p.n levels (physicalX p.n s) (physicalW p.n s) (physicalValues p.n s) (g.indices 180013) g:=by
    rw [metaPtr];apply view.transport liveSource
    · intro idx hi
      exact (frame idx (by change idx<a.indices 31;omega)).trans (old idx (by omega))
    · intro k hk
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl <;>
        exact (ports _ (by decide) (by decide)).trans (keep _ (by decide) (by decide) (by decide))
  have recordG(side:Bool):FinalQRecord p.n (finalBits p.n) (tailAddress side g) (g.indices 183049) g.memory (q side)
      (fun b i j=>complexPlane b (raw side i j)):=by
    have sidePtr:g.indices (descriptorArenaPort side)=a.indices (descriptorArenaPort side):=by
      cases side <;> exact ports _ (by decide) (by decide)
    have addr:tailAddress side g=tailAddress side a:=by
      unfold tailAddress;rw [sidePtr];exact congrArg (fun i=>a.indices (descriptorArenaPort side)+21*i) port0
    have rc:a.indices 180012=groupCount (orderedLevel levels):=pre.count
    have space:=pre.records side
    have room:tailAddress side a+21≤a.indices 31:=by unfold tailAddress;rw [rc];omega
    rw [addr,floor]
    exact (record side).within_prefix room frame
  have order:=prepared_r_order_word pre0 rfl second hg
  have rptr:=ports 183040 (by decide) (by decide)
  have lptr:=ports 183041 (by decide) (by decide)
  have countZ:a.indices 180012=z.indices 180012:=keep 180012 (by decide) (by decide) (by decide)
  have aside:g.indices 183041=g.indices 183040+21*(g.indices 180012+1):=by
    have rightG:g.indices 183040=z.indices 31:=rptr.trans right
    have leftG:g.indices 183041=z.indices 31+21*(z.indices 180012+1):=lptr.trans left
    have countG:g.indices 180012=z.indices 180012:=port0.trans countZ
    rw [leftG,rightG,countG]
  have split:g.indices 180013+5*p.n≤g.indices 183040:=by rw [metaPtr,rptr.trans right];exact dir
  have rightG:g.indices 183040=z.indices 31:=rptr.trans right
  have countG:g.indices 180012=z.indices 180012:=port0.trans countZ
  have freshG(side b:Bool):g.indices 183040+42*(g.indices 180012+1)≤q side (if b then 4 else 3) ∧
      g.indices 183040+42*(g.indices 180012+1)≤q side (if b then 6 else 5):=by
    rw [rightG,countG];exact fresh side b
  have memG(y:ℕ)(small:y<s.indices 31):g.memory y=s.memory y:=
    (frame y (lt_of_lt_of_le small (sourceLow.trans oldBound))).trans (originalWords y small)
  have preserved(k:ℕ)(hk:k∈NLARootBatch.Preservation.savedPorts):g.indices k=s.indices k:=by
    have ss:=NLARootBatch.Preservation.safe_execution NLARootBatch.Preservation.safe_source_selector scan hk
    have aa:=NLARootBatch.Preservation.actual_factor_q_control first hk
    have pk:g.indices k=a.indices k:=by
      apply ports;all_goals simp only [NLARootBatch.Preservation.savedPorts,List.mem_cons,List.not_mem_nil,or_false] at hk
      all_goals rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact pk.trans (aa.trans ss)
  have bankPointer(side:Bool):g.indices (if side then 178111 else 178241)=a.indices (if side then 178111 else 178241):=by
    cases side
    · exact ports _ (by decide) (by decide)
    · exact prepared_transposes_restore_left a0 rfl p.n pre.dim (pre.sourceLive false) (pre.sourceLive true) second hg
  have bankSpan(side:Bool):g.indices (if side then 178111 else 178241)+2*(p.n*p.n)≤g.indices 183040:=by
    rw [bankPointer,rightG]
    cases side
    · change a.indices 178241+2*(p.n*p.n)≤z.indices 31
      rw [keep _ (by decide) (by decide) (by decide)]
      simpa [denseSize,Nat.mul_assoc] using rLive
    · change a.indices 178111+2*(p.n*p.n)≤z.indices 31
      rw [keep _ (by decide) (by decide) (by decide)]
      simpa [denseSize,Nat.mul_assoc] using dense.live
  have matrixData(side:Bool)(i j:ℕ)(hi:i<p.n)(hj:j<p.n):
      NLAPolynomialDegree.readComplex g.memory (g.indices (if side then 178111 else 178241)) (j*p.n+i)=extendR (if side then V else R) i j:=by
    rw [bankPointer]
    have room:=pre.sourceLive side
    have up:=Nat.mul_le_mul_right p.n hj;rw [Nat.succ_mul] at up
    have word:=pre.source side (⟨i,hi⟩:Fin p.n) (⟨j,hj⟩:Fin p.n)
    rw [show extendR (if side then V else R) i j=(if side then V else R) ⟨i,hi⟩ ⟨j,hj⟩ by simp [extendR,hi,hj]]
    apply Eq.trans _ word
    apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ frame
    change a.indices (if side then 178111 else 178241)+2*(j*p.n+i)+2≤a.indices 31;omega
  let out:=relocateState actualBatchWithFinalQ.length g
  have outChecks(side:Bool):RDirectoryReady (orderedLevel levels) side (extendR (if side then V else R)) out:=by
    have h:=checks side
    exact ⟨h.positive,h.dimension,h.rowsStored,h.rows,h.width,h.live,h.budget,h.input,h.bound,h.floorLive,h.recordLow,h.metadataLow,h.arrayLow⟩
  have outView:SourceView p.n levels (physicalX p.n s) (physicalW p.n s) (physicalValues p.n s) (out.indices 180013) out:=
    viewG.transport viewG.live (fun _ _=>rfl) (fun _ _=>rfl)
  have cap:g.indices 31≤selected.indices 31+400*(p.n+1)^3:=by
    change g.indices 31=a.indices 31+4*p.n+4*(p.n*p.n) at fin
    rw [fin];nlinarith only [initialArea,Nat.zero_le (p.n^3),Nat.zero_le (p.n^2),Nat.zero_le p.n]
  refine ⟨_,out,Q,R,U,V,q,raw,execute_sequence _ _ _ _ _ _ _ first ha second,halted_sequence _ _ _ hg,?_,cap,
    cq,cu,outChecks,recordG,basis,unused,count,
    port2.trans ((keep 180000 (by decide) (by decide) (by decide)).trans dim),order,aside,split,sourceLow.trans_eq rightG.symm,freshG,memG,preserved,(fun side=>⟨bankSpan side,fun i hi j hj=>matrixData side i j hi hj⟩),outView⟩
  change u+1+w≤_;omega
end NLARootBatch.FinalQ
end
