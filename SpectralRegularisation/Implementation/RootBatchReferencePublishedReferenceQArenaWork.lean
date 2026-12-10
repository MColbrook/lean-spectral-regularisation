module

public import SpectralRegularisation.Implementation.RootAssemblyQObservedStorageFloorWork
public import SpectralRegularisation.Implementation.RootBatchReferenceUsableReferenceFactorsArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyFactorsOriginalMemoryWork
public import SpectralRegularisation.Implementation.RootAssemblyQAllocatedStorageFloorWork
public import SpectralRegularisation.Implementation.RootAssemblyQOriginalBatchRecordsWork
public import SpectralRegularisation.Implementation.RootAssemblyQDenseSourceEqualityWork
public import SpectralRegularisation.Implementation.RootAssemblyQAllocatedRecordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace NLARootBatch.FinalQ
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferencePrecisionMachine NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups
  NLARootBatch.Packed NLARootRecurrentSelector NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence NLARootMixedQR
open scoped Matrix.Norms.L2Operator InnerProduct

theorem final_q_storage_from_observed_batch_with_arena {p:Parameters} {A base:CMatrix p.n} {j v:ℕ} {s ready selected:MachineState}
    (obs:RoundObservation p A base j s ready selected) (controls:RoundControls p s)
    (scan:execute secondSelector v {s with pc:=0}=some selected) (done:Halted secondSelector selected) (flag:selected.indices 114016=2):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let bits:=fun i=>2^orderedLevel levels i
    let x:=fun side i=>observedSource side (physicalX p.n s) (physicalW p.n s) (sortedPermutation levels i)
    ∃ (t:ℕ) (f z:MachineState) (Q R U V:CMatrix p.n) (q:Bool→ℕ→ℕ) (raw:Bool→ℕ→ℕ→ℂ),
      execute actualBatchWithFinalQ t {selected with pc:=0}=some f ∧ Halted actualBatchWithFinalQ f ∧ t≤161025000*p.n^2*p.L+10 ∧ f.indices 31≤selected.indices 31+300*(p.n+1)^3 ∧
      QRPrefix le_rfl (x false) bits Q R ∧ QRPrefix le_rfl (x true) bits U V ∧
      (∀ side, FinalQRecord p.n (finalBits p.n) (tailAddress side f) (f.indices 31) f.memory (q side)
        (fun b i j=>complexPlane b (raw side i j))) ∧
      (∀ side,finalBasisMatrix p.n (fun b i j=>complexPlane b (raw side i j))=if side then U else Q) ∧
      (∀ side,∀ k,7≤k → q side k=0) ∧
      f.indices 183040=z.indices 31 ∧ f.indices 183041=z.indices 31+21*(z.indices 180012+1) ∧
      f.indices 31=z.indices 31+42*(z.indices 180012+1)+8*(p.n*p.n)+12*p.n ∧
      (∀ y,y<z.indices 31 → f.memory y=z.memory y) ∧
      (∀ k,k∈persistentPorts → k≠183040 → k≠183041 → f.indices k=z.indices k) ∧
      z.indices 180000=p.n ∧ z.indices 180012=NLARootBatch.OccupiedGroups.groupCount (orderedLevel levels) ∧
      SourceView p.n levels (physicalX p.n s) (physicalW p.n s) (physicalValues p.n s) (z.indices 180013) z ∧
      (∀ h,StoredRun (orderedLevel levels) (z.indices 180013) h z.memory) ∧ z.indices 180013+5*p.n≤z.indices 31 ∧
      (∀ i j:Fin p.n,bankEntry z 178240 p.n j.val i.val=Q i j) ∧
      (∀ i j:Fin p.n,bankEntry z 178241 p.n j.val i.val=R i j) ∧ DenseFactors U V z ∧
      z.indices 178240+denseSize p.n≤z.indices 178241 ∧ z.indices 178241+denseSize p.n≤z.indices 31 ∧
      (∀ i j,‖R i j‖≤4) ∧ (∀ i j,‖V i j‖≤4) ∧
      (∀ side b:Bool,z.indices 31+42*(z.indices 180012+1)≤q side (if b then 4 else 3) ∧
        z.indices 31+42*(z.indices 180012+1)≤q side (if b then 6 else 5)) ∧
      s.indices 31≤z.indices 31 ∧ (∀ y,y<s.indices 31 → f.memory y=s.memory y) := by
  intro levels bits x
  obtain ⟨u,z,Q,R,U,V,first,hz,ct,initialArea,cq,cu,uq,uu,qword,rword,dense,count,source,rows,dim,dirSpan,qrSpace,rSpace,rBound,vBound,_⟩:=
    usable_factors_from_batch_exit_with_arena obs controls scan done flag
  let a:MachineState:={z with pc:=0}
  have leftSpan:=dense.separate
  have leftEnd:=dense.live
  have live(side:Bool):a.indices (qPort side)+2*(p.n*p.n)≤a.indices 31:=by
    cases side
    · change z.indices 178240+denseSize p.n≤z.indices 31;omega
    · change z.indices 178110+denseSize p.n≤z.indices 31;omega
  have n1:1≤p.n:=by have :=p.order;omega
  have er:=plain_q_entries a false Q qword uq
  have el:=plain_q_entries a true U dense.columns uu
  have units(side:Bool):∀ i<p.n,∀ j<p.n,‖plainQ a side p.n i j‖≤1:=by cases side;exact er.1;exact el.1
  obtain ⟨w,g,q,raw,second,hg,time,records,entriesAt,unused,rs,ls,heap,old,keep,fresh⟩:=
    allocated_final_q_records_with_floor a rfl p.n p.L n1 p.level_positive (level_floors p).2.1 dim live units
  have expected(side:Bool):finalBasisMatrix p.n (fun b i j=>complexPlane b (raw side i j))=if side then U else Q:=by
    apply tail_basis_is_q
    intro i k
    rw [entriesAt side i.val i.isLt k.val k.isLt]
    cases side
    · exact er.2 i k
    · exact el.2 i k
  obtain ⟨grows,memory⟩:=batch_factors_preserve_input obs controls scan done flag first hz
  have gr:=NLARootBatch.OccupiedGroups.count_le_dimension (orderedLevel levels)
  have cap:g.indices 31≤selected.indices 31+300*(p.n+1)^3:=by
    change g.indices 31=z.indices 31+42*(z.indices 180012+1)+8*(p.n*p.n)+12*p.n at heap
    rw [heap,count];nlinarith only [gr,initialArea,Nat.zero_le (p.n^2),Nat.zero_le (p.n^3),Nat.zero_le p.n]
  refine ⟨_,_,z,Q,R,U,V,q,raw,execute_sequence _ _ _ _ _ _ _ first hz second,halted_sequence _ _ _ hg,?_,cap,
    cq,cu,records,expected,unused,rs,ls,heap,old,keep,dim,count,source,rows,dirSpan,qword,rword,dense,qrSpace,rSpace,rBound,vBound,fresh,grows,fun y hy=>(old y (hy.trans_le grows)).trans (memory y hy)⟩
  change u+1+w≤_
  nlinarith only [ct,time]
end NLARootBatch.FinalQ
end
