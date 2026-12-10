module

public import SpectralRegularisation.Implementation.RootBatchReferencePairLevelTickWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 17000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction

def pairLevelIKept(q:ℕ):Prop:=ticketIndexKept q ∧ q∉[190345,191510,191512]
def pairLevelRKept(q:ℕ):Prop:=ticketRealKept q ∧ q≠190368
instance(q:ℕ):Decidable (pairLevelIKept q):=inferInstanceAs (Decidable (_ ∧ _))
instance(q:ℕ):Decidable (pairLevelRKept q):=inferInstanceAs (Decidable (_ ∧ _))

structure PairLevelFamily {n:ℕ}(x:Fin n→ℂ)(rows:List (Fin n))(lo T B:ℕ)(a:MachineState):Prop where
  inputs:PairSweepInputs x rows lo T B a
  below:lo≤T
  room:∀ h,lo≤h → h≤T → B+h*levelStorageWords n+levelStorageWords n≤a.indices 31
  stored:∀ h,lo≤h → h≤T → StoredSpatialLevel x h (B+h*levelStorageWords n) a.memory

structure PairLevelPrefix {n:ℕ}(x:Fin n→ℂ)(rows:List (Fin n))(lo T:ℕ)(a:MachineState)(v:ℕ)(g:MachineState):Prop where
  offset:g.indices 191510=v
  height:g.indices 191511=T+1-lo
  zero:g.indices 190575=0
  level:g.indices 190345=lo+v
  radix:g.registers 190368=(2:ℝ)^(lo+v)
  frontier:g.indices 31=a.indices 31+2*(v*rows.length)
  ix:∀ q,pairLevelIKept q → g.indices q=a.indices q
  reals:∀ q,pairLevelRKept q → g.registers q=a.registers q
  frame:∀ z,z<a.indices 31 ∨ a.indices 31+2*(v*rows.length)≤z → g.memory z=a.memory z
  tickets:∀ j,j<v → ∀ i:Fin rows.length,PairTicket x (lo+j) rows[i.val] (a.indices 31+2*(j*rows.length+i.val)) g.memory

theorem PairLevelPrefix.current {n lo T B j:ℕ}{x:Fin n→ℂ}{rows:List (Fin n)}{a g:MachineState}
    (data:PairLevelFamily x rows lo T B a)(v:PairLevelPrefix x rows lo T a j g)(cap:j<T+1-lo):
    PairSweepInputs x rows (lo+j) T B g:=by
  have h:lo+j≤T:=by omega
  have room:=data.room (lo+j) (by omega) h
  have old:=data.inputs
  have grown:a.indices 31≤g.indices 31:=v.frontier.symm ▸ Nat.le_add_right _ _
  have pre(z:ℕ)(low:z<a.indices 31):g.memory z=a.memory z:=v.frame z (Or.inl low)
  have level:SpatialLevelReady x (lo+j) B g:=⟨(v.ix _ (by decide)).trans old.ready.dimension,v.level,
    (v.ix _ (by decide)).trans old.ready.stride,(v.ix _ (by decide)).trans old.ready.startAddr,(v.ix _ (by decide)).trans old.ready.depth,
    (v.ix _ (by decide)).trans old.ready.leaves,v.radix,room.trans grown,
    (data.stored (lo+j) (by omega) h).transport (fun z _ lt=>pre z (lt.trans_le room))⟩
  have listPtr:=v.ix 190480 (by decide)
  have ordPtr:=v.ix 190544 (by decide)
  have pathPtr:=v.ix 190340 (by decide)
  refine ⟨level,(v.ix _ (by decide)).trans old.depth,(v.ix _ (by decide)).trans old.rowCount,?_,?_,?_,?_,?_⟩
  · rw [listPtr];exact old.rowWords.transport (fun z _ lt=>pre z (lt.trans_le old.rowFit))
  · rw [listPtr];exact old.rowFit.trans grown
  · refine ⟨?_,?_⟩
    · rw [ordPtr];exact old.table.bound.trans grown
    · intro t bound;rw [ordPtr,pre _ (by have:=old.table.bound;omega)];exact old.table.words t bound
  · rw [pathPtr];exact old.pathFit.trans grown
  · rw [pathPtr];exact path_from_prefix x T _ (a.indices 31) _ _ old.pathFit pre old.path
end NLARootBatch.MomentGeometry
end
