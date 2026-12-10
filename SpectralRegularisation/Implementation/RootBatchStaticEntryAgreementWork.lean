module

public import SpectralRegularisation.Implementation.RootBatchStaticSourcePrefixWork
public import SpectralRegularisation.Implementation.RootBatchPaperRowFromPrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
theorem static_entry_agreement {a f : MachineState} {left : Bool} {N m j : ℕ}
    (fr : SelectedSourcePrefix a f left) (index : f.indices 143010=j) (lt : j<m)
    (queries : a.indices 177010+2*m≤a.indices 177011)
    (safe : a.indices 177011+2≤a.indices (directionPanel left))
    (room : panelOffset (a.indices (directionPanel left)) N m≤a.indices 177027) :
    let b:=originalScene a left j
    let c:=selectedSceneInput f left
    GroupEntryPrefix (allocatedTarget b) (allocatedTarget c) (a.indices 177011+2) ∧
      c.indices 133002=b.indices 133002 ∧ c.indices 31=b.indices 31 ∧
      directionSlot (allocatedTarget c) left=directionSlot (allocatedTarget b) left :=by
  let s:=atSelectedOrdinal a j
  let B:=selectedSceneInput s left
  let C:=selectedSceneInput f left
  change GroupEntryPrefix (allocatedTarget B) (allocatedTarget C) _ ∧ C.indices 133002=B.indices 133002 ∧ C.indices 31=B.indices 31 ∧ _
  have port (k : ℕ) (h : selectedPersistent k=true) (ne : k≠143010) : f.indices k=s.indices k:=
    (fr.metadata k h ne).trans (ordinal_port a j k ne).symm
  have cell:=port 177011 (by decide) (by decide)
  have cap:=port 177027 (by decide) (by decide)
  have dn:=port 177003 (by decide) (by decide)
  have dir:=port (sourcePort left 177012) (by cases left <;> decide) (by cases left <;> decide)
  have num:=port (sourcePort left 177014) (by cases left <;> decide) (by cases left <;> decide)
  have wid:=port (sourcePort left 177016) (by cases left <;> decide) (by cases left <;> decide)
  have raw:=port (sourcePort left 177018) (by cases left <;> decide) (by cases left <;> decide)
  have j0 : s.indices 143010=j:=by simp [s,atSelectedOrdinal]
  obtain ⟨b0,b31,bNode,bdir,bcnt,bwidth,bactive,bix,_,_⟩:=selected_scene_ports s left
  obtain ⟨c0,c31,cNode,cdir,ccnt,cwidth,cactive,cix,_,_⟩:=selected_scene_ports f left
  have top : C.indices 31=B.indices 31:=c31.trans (cap.trans b31.symm)
  have dim : C.indices 0=B.indices 0:=c0.trans (dn.trans b0.symm)
  have cnt : C.indices 133002=B.indices 133002:=ccnt.trans (num.trans bcnt.symm)
  have ind : C.indices 143010=B.indices 143010:=cix.trans (index.trans (j0.symm.trans bix.symm))
  have active : C.indices (selectedPanel left)=B.indices (selectedPanel left):=cactive.trans (raw.trans bactive.symm)
  have other : C.indices (selectedPanel (!left))=B.indices (selectedPanel (!left)):=
    (inactive_scene_panel f left).trans (fr.inactive.trans ((inactive_scene_panel s left).trans
      (ordinal_port a j _ (by cases left <;> decide))).symm)
  obtain ⟨bd,bt,bi,bp⟩:=allocated_group_ports B
  obtain ⟨cd,ct,ci,cp⟩:=allocated_group_ports C
  obtain ⟨_,_,_,bsum,bscratch,_,bw⟩:=allocated_target_layout B
  obtain ⟨_,_,_,csum,cscratch,_,cw⟩:=allocated_target_layout C
  have space : a.indices 177011+2≤B.indices 31:=by
    have y:=b31.trans (ordinal_port a j 177027 (by decide))
    unfold panelOffset at room;change B.indices 31=_ at y;omega
  have eqPrefix : ∀ x, x<a.indices 177011+2 → C.memory x=B.memory x :=
    selected_scene_source_prefix fr index lt queries safe room
  have acPrefix : ∀ x, x<C.indices 31 → (allocatedTarget C).memory x=C.memory x := allocated_target_prefix C
  have abPrefix : ∀ x, x<B.indices 31 → (allocatedTarget B).memory x=B.memory x := allocated_target_prefix B
  have view : GroupEntryPrefix (allocatedTarget B) (allocatedTarget C) (a.indices 177011+2):=by
    refine ⟨?_,cd.trans (cdir.trans (dir.trans (bdir.symm.trans bd.symm))),?_,cw.trans (cwidth.trans (wid.trans (bwidth.symm.trans bw.symm))),
      ci.trans (ind.trans bi.symm),csum.trans (top.trans bsum.symm),ct.trans (cNode.trans (cell.trans (bNode.symm.trans bt.symm))),?_⟩
    · intro x hx
      have lo : x<B.indices 31:=hx.trans_le space
      have lc : x<C.indices 31 := by rw [top]; exact lo
      exact Eq.trans (acPrefix x lc) (Eq.trans (eqPrefix x hx) (abPrefix x lo).symm)
    · rw [cscratch,bscratch,top,dim]
    · intro side
      by_cases eq : side=left
      · subst side;exact (cp left).trans (active.trans (bp left).symm)
      · have side' : side=(!left):=by cases side <;> cases left <;> simp_all
        subst side;exact (cp _).trans (other.trans (bp _).symm)
  refine ⟨view,cnt,top,?_⟩
  change directionSlot (allocatedTarget (selectedSceneInput f left)) left=directionSlot (allocatedTarget (selectedSceneInput s left)) left
  rw [current_source_slot,current_source_slot];unfold sourceRowSlot
  rw [port _ (by cases left <;> decide) (by cases left <;> decide),index,j0,dn]
end NLARootBatch.Packed
end
