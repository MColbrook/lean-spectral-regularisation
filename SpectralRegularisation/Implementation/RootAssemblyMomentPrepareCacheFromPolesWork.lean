module

public import SpectralRegularisation.Implementation.RootAssemblyMomentLevelsFromPolesWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialCacheInvariantWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.MomentConstruction
open NLARootBatch.MomentGeometry DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed
local instance (i:ℕ):Decidable (strideChanges i):=by unfold strideChanges;infer_instance
def finishSpatialControls:=sequenceProgram priceSpatialStride startSpatialSweep
def prepareSpatialCache:=sequenceProgram levelsFromPoles finishSpatialControls
theorem finish_spatial_controls {k T:ℕ}(a:MachineState)(pc:a.pc=0)(dim:a.indices 190490=k)(depth:a.indices 190302=T):
    ∃f,execute finishSpatialControls (4*Nat.clog 2 (k+1)+24) a=some f ∧ Halted finishSpatialControls f ∧
      f.indices 190425=Nat.clog 2 (k+1) ∧ f.indices 190365=2^Nat.clog 2 (k+1) ∧ f.indices 190492=levelStorageWords k ∧
      f.indices 190521=0 ∧ f.indices 190345=0 ∧ f.indices 190524=T+1 ∧ f.registers 190368=1 ∧ f.memory=a.memory ∧
      (∀i,¬strideChanges i → i∉[190521,190345,190529,190524] → f.indices i=a.indices i) ∧
      ∀i,i≠190368 → f.registers i=a.registers i:=by
  obtain ⟨g,ex,hg,H,pow,W,mem,regs,idx⟩:=publish_spatial_stride a pc k dim
  obtain ⟨f,next,hf,first,zero,cap,one,mf,iy,ry⟩:=start_spatial_sweep {g with pc:=0} rfl
  have full:=execute_sequence _ _ _ _ _ _ _ ex hg next
  let out:=relocateState priceSpatialStride.length f
  have run:execute finishSpatialControls ((4*Nat.clog 2 (k+1)+17)+1+6) a=some out:=full
  have clock:(4*Nat.clog 2 (k+1)+17)+1+6=4*Nat.clog 2 (k+1)+24:=by omega
  rw [clock] at run
  refine ⟨out,run,halted_sequence _ _ _ hf,
    (iy _ (by decide)).trans H,(iy _ (by decide)).trans pow,(iy _ (by decide)).trans W,first,zero,
    cap.trans (congrArg (·+1) ((idx _ (by decide)).trans depth)),one,mf.trans mem,?_,?_⟩
  · intro i a1 a2;exact (iy _ a2).trans (idx _ a1)
  · intro i no;exact (ry _ no).trans (congrFun regs i)

theorem prepare_cache_from_pole_words {n d p floor T:ℕ}(side:Bool)(x:Fin (n-d)→ℂ)(R:ℕ→ℕ→ℂ)(a:MachineState)(pc:a.pc=0)
    (dim:a.indices 180000=n)(cut:a.indices 185150=d)(depth:a.indices 190302=T)(span:a.indices 181231+2*(n-d)≤a.indices 31)
    (poles:∀i:Fin (n-d),NLAPolynomialDegree.readComplex a.memory (a.indices 181231) i.val=x i)(norm:∀i,‖x i‖≤2)
    (order:2≤n)(bank:IntegerGramBank n d p R (a.indices (mantissaPort side)) a)
    (before:a.indices (mantissaPort side)+2*((n-d)*(n-d))≤a.indices (gramDirectoryPort side))
    (finish:slotEnd (a.indices (gramDirectoryPort side)) (T+1) (n-d)≤floor)(floorLive:floor≤a.indices 31)
    (width:a.indices 187462=n-d)(bits:a.indices 187463=momentPackingBits n p)
    (H:a.registers 187465=(groupMantissa (momentPackingBits n p):ℝ))(P:a.registers 187466=((2^(26*momentPackingBits n p):ℕ):ℝ))
    (scanWidth:a.indices 190522=n-d):
    let B:=a.indices 31+(n-d)*pathSize T
    ∃t f,execute prepareSpatialCache t a=some f ∧ Halted prepareSpatialCache f ∧
      t≤pathLevelClock (n-d) T+1+(4*Nat.clog 2 ((n-d)+1)+24) ∧
      SpatialCacheInput p floor B (T+1) side x R f ∧ f.indices 190345=0 ∧ f.indices 190521=0 ∧
      f.indices 190522=n-d ∧ f.indices 190524=T+1 ∧ f.registers 190368=1 ∧ f.indices 31=B+(T+1)*levelStorageWords (n-d) ∧
      (∀z,z<a.indices 31 → f.memory z=a.memory z) ∧ (∀i∈spatialSourcePorts,f.indices i=a.indices i) ∧
      ∀i∈[187464,187465,187466],f.registers i=a.registers i:=by
  intro B
  obtain ⟨u,g,ex,hg,time,top,dimLow,beg,stored,old,ix,rr⟩:=levels_from_poles x a pc dim cut depth span poles norm
  let g0:MachineState:={g with pc:=0}
  obtain ⟨f,ctl,hf,dep,leaves,stride,zero,level,lim,one,mem,iy,ry⟩:=finish_spatial_controls g0 rfl dimLow ((ix _ (by decide)).trans depth)
  let out:=relocateState levelsFromPoles.length f
  have keep(i:ℕ)(fi:i∈spatialSourcePorts):out.indices i=a.indices i:=by
    have safe:∀i∈spatialSourcePorts,¬strideChanges i ∧ i∉[190521,190345,190529,190524]:=by decide +kernel
    exact (iy i (safe i fi).1 (safe i fi).2).trans (ix _ fi)
  have keepR(i:ℕ)(fi:i∈[187464,187465,187466]):out.registers i=a.registers i:=by
    have safe:∀i∈[187464,187465,187466],i≠190368:=by decide +kernel
    exact (ry i (safe i fi)).trans (rr _ fi)
  have front:out.indices 31=B+(T+1)*levelStorageWords (n-d):=(iy _ (by decide) (by decide)).trans top
  have after:a.indices 31≤B:=Nat.le_add_right _ _
  have grow:a.indices 31≤out.indices 31:=after.trans ((Nat.le_add_right _ _).trans_eq front.symm)
  have words:∀i,i<a.indices 31 → out.memory i=a.memory i:=fun i h=>(congrFun mem i).trans (old i h)
  have staticP:out.indices (mantissaPort side)=a.indices (mantissaPort side):=by cases side <;>exact keep _ (by decide)
  have staticD:out.indices (gramDirectoryPort side)=a.indices (gramDirectoryPort side):=by cases side <;>exact keep _ (by decide)
  have init:SpatialCacheInput p floor B (T+1) side x R out:=by
    refine ⟨norm,order,?_,?_,?_,floorLive.trans grow,(keep _ (by decide)).trans width,(keep _ (by decide)).trans bits,
      (keepR _ (by decide)).trans H,(keepR _ (by decide)).trans P,(iy _ (by decide) (by decide)).trans dimLow,
      stride,(iy _ (by decide) (by decide)).trans beg,dep,leaves,floorLive.trans after,?_,?_⟩
    · rw [staticP];exact bank.copy grow words
    · rw [staticP,staticD];exact before
    · rw [staticD];exact finish
    · intro h hl;rw [front];have t:=Nat.mul_le_mul_right (levelStorageWords (n-d)) hl;rw [Nat.succ_mul] at t;omega
    · intro h hl;change StoredSpatialLevel _ _ _ f.memory;rw [mem];exact stored h (by omega)
  refine ⟨_,out,execute_sequence _ _ _ _ _ _ _ ex hg ctl,halted_sequence _ _ _ hf,?_,init,level,zero,
    (keep _ (by decide)).trans scanWidth,lim,one,front,words,keep,keepR⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right time 1) _
end NLARootBatch.MomentConstruction
end
