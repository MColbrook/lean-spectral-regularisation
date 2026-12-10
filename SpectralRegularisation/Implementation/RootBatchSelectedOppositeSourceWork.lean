module

public import SpectralRegularisation.Implementation.RootBatchFrozenSelectedPanelWork
public import SpectralRegularisation.Implementation.RootBatchStaticEntryAgreementWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
theorem SelectedScanFrame.before_node {a f : MachineState} {side : Bool} {N m j : ℕ}
    (fr : SelectedScanFrame a f side N j) (safe : a.indices 177011+2≤a.indices (directionPanel side))
    (room : panelOffset (a.indices (directionPanel side)) N m≤a.indices 177027) :
    SelectedSourcePrefix a f side:=by
  refine ⟨fr.metadata,fr.inactive,?_⟩
  intro x hx;unfold panelOffset at room
  exact fr.words x (by omega) (Or.inl hx) (Or.inl (by omega))
theorem SelectedSourcePrefix.trans {a f g : MachineState} {left : Bool}
    (h : SelectedSourcePrefix a f left) (k : SelectedSourcePrefix f g left) :
    SelectedSourcePrefix a g left:=by
  refine ⟨fun i hi ne=>(k.metadata i hi ne).trans (h.metadata i hi ne),k.inactive.trans h.inactive,?_⟩
  intro x hx;have ptr:=h.metadata 177011 (by decide) (by decide)
  exact (k.early x (ptr ▸ hx)).trans (h.early x hx)
/-- A completed opposite panel may have changed below the common scratch
frontier. Only the original immutable source prefix enters the proof. -/
theorem FrozenSelectedPanel.next_inputs {N m : ℕ} {a f : MachineState} {left : Bool} {row : ℕ→PaperRow N}
    (book : FrozenSelectedPanel a left row m) (pre : SelectedSourcePrefix a f left) :
    SelectedScanInputs f left row m:=by
  have ptr:=pre.metadata 177011 (by decide) (by decide)
  have top:=pre.metadata 177027 (by decide) (by decide)
  have dest:=pre.metadata (directionPanel left) (by cases left <;> decide) (by cases left <;> decide)
  have safe : f.indices 177011+2≤f.indices (directionPanel left):=by rw [ptr,dest];exact book.safe
  have room : panelOffset (f.indices (directionPanel left)) N m≤f.indices 177027:=by rw [dest,top];exact book.room
  refine ⟨(pre.metadata 177003 (by decide) (by decide)).trans book.dim,(pre.metadata 177004 (by decide) (by decide)).trans book.total,safe,room,?_⟩
  intro g j lt index fr
  obtain ⟨agreement,count,front,slot⟩:=static_entry_agreement (pre.trans (fr.before_node safe room)) index lt book.queries book.safe book.room
  apply (book.entry j lt).from_prefix (book.spans j lt) agreement _ count front slot
  obtain ⟨_,_,_,start,_,_,_⟩:=allocated_target_layout (originalScene a left j)
  have cap:=(selected_scene_ports (atSelectedOrdinal a j) left).2.1
  have cap' : (originalScene a left j).indices 31=a.indices 177027:=cap.trans (ordinal_port a j 177027 (by decide))
  have room':=book.room;have safe':=book.safe;unfold panelOffset at room';rw [start,cap'];omega
end NLARootBatch.Packed
end
