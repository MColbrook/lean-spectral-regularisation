module

public import SpectralRegularisation.Implementation.RootBatchReferenceQueryRegionWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSourceLevelsWithPathsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentPrepareCacheFromPolesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceOrdinalTableWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.MomentConstruction NLARootBatch.LocalTarget
theorem current_query_geometry_above {n d T:ℕ}(x:Fin (n-d)→ℂ)(a:MachineState)(pc:a.pc=0)
    (dim:a.indices 180000=n)(cut:a.indices 185150=d)(depth:a.indices 190302=T)
    (space:a.indices 181231+2*(n-d)≤a.indices 31)(nodes:∀i,NLAPolynomialDegree.readComplex a.memory (a.indices 181231) i.val=x i)
    (rad:∀i,‖x i‖≤2):
    let k:=n-d
    let base:=a.indices 31+k*pathSize T
    let B:=base+(T+1)*levelStorageWords k
    ∃t f,execute currentQueryGeometry t a=some f ∧ Halted currentQueryGeometry f ∧
      t≤pathLevelClock k T+4*Nat.clog 2 (k+1)+6*(k+1)+38 ∧
      f.indices 31=B+(k+1) ∧ QuerySource x T base (B+(k+1)) f ∧
      (∀y,y<a.indices 31 → f.memory y=a.memory y) ∧ HierarchyFloor base (a.indices 31) f:=by
  intro k base B
  obtain ⟨u,g,ex,hg,fee,front,sz,begin,sorted,old,idx,_,path,rows⟩:=levels_from_poles_with_paths x a pc dim cut depth space nodes rad
  let g0:MachineState:={g with pc:=0}
  obtain ⟨c,run,hc,ht,leaves,stride,_,_,_,_,cm,ci,_⟩:=finish_spatial_controls (k:=k) (T:=T) g0 rfl sz ((idx _ (by decide)).trans depth)
  let c0:MachineState:={c with pc:=0}
  have cs:c0.indices 190490=k:=(ci _ (by unfold strideChanges;decide) (by decide)).trans sz
  obtain ⟨v,f,ord,hf,fv,ptr,stop,words,fm,fi,_⟩:=make_ordinals k c0 rfl cs
  have cb:c0.indices 31=B:=(ci _ (by unfold strideChanges;decide) (by decide)).trans front
  have fg:f.indices 31=B+(k+1):=stop.trans (congrArg (·+(k+1)) cb)
  have mem(y:ℕ)(lo:y<B):f.memory y=g.memory y:=(fm _ (cb.symm ▸ lo)).trans (congrFun cm y)
  have lo:a.indices 31≤base:=Nat.le_add_right _ _
  have mid:base≤B:=Nat.le_add_right _ _
  let out:=relocateState levelsFromPoles.length (relocateState finishSpatialControls.length f)
  have Lroom(h:ℕ)(hh:h≤T):base+h*levelStorageWords k+levelStorageWords k≤B:=by
    dsimp only [B];rw [Nat.add_assoc,←Nat.succ_mul];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ hh)) _
  have data:QuerySource x T base (B+(k+1)) out:=by
    refine ⟨fg.ge,(fi _ (by decide)).trans cs,(fi _ (by decide)).trans ((ci _ (by unfold strideChanges;decide) (by decide)).trans ((idx _ (by decide)).trans depth)),
      (fi _ (by decide)).trans stride,(fi _ (by decide)).trans ((ci _ (by unfold strideChanges;decide) (by decide)).trans begin),(fi _ (by decide)).trans ht,
      (fi _ (by decide)).trans leaves,?_,?_,?_,?_,?_,?_⟩
    · intro h hh;exact (Lroom h hh).trans (Nat.le_add_right _ _)
    · intro h hh;apply (sorted h hh).transport
      intro y _ hi
      exact mem _ (hi.trans_le (Lroom h hh))
    · change f.indices 190340+_≤_
      rw [(fi _ (by decide)).trans ((ci _ (by unfold strideChanges;decide) (by decide)).trans path)];exact mid.trans (Nat.le_add_right _ _)
    · change ∀i,PathWords x T (f.indices 190340) f.memory i
      rw [(fi _ (by decide)).trans ((ci _ (by unfold strideChanges;decide) (by decide)).trans path)]
      exact path_from_prefix x T _ B g.memory f.memory mid mem rows
    · change f.indices 190544+(k+1)≤_;rw [ptr,cb]
    · exact words
  change u≤pathLevelClock k T at fee
  have sub:=execute_sequence _ _ _ _ _ _ _ run hc ord
  have high:HierarchyFloor base (a.indices 31) out:=by
    refine ⟨lo,?_,?_⟩
    · change a.indices 31≤f.indices 190340
      rw [(fi _ (by decide)).trans ((ci _ (by unfold strideChanges;decide) (by decide)).trans path)]
    · change a.indices 31≤f.indices 190544;rw [ptr,cb];exact lo.trans mid
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hg sub,halted_sequence _ _ _ (halted_sequence _ _ _ hf),
    by change u+1+(4*Nat.clog 2 (k+1)+24+1+v)≤_;omega,fg,data,(fun y hy=>(mem y (hy.trans_le (lo.trans mid))).trans (old y hy)),high⟩
end NLARootBatch.MomentGeometry
end
