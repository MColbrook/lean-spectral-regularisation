module

public import SpectralRegularisation.Implementation.RootBatchSelectedEntryAgreementWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
/-- All hypotheses concern the memory and directory at the scan entry.
These finite specifications quantify only the selected ordinal, not an
intermediate machine state or any execution trace. -/
structure FrozenSelectedPanel {N : ℕ} (a : MachineState) (left : Bool) (row : ℕ→PaperRow N) (m : ℕ) : Prop where
  dim : a.indices 177003=N
  total : a.indices 177004=m
  safe : a.indices 177011+2≤a.indices (directionPanel left)
  room : panelOffset (a.indices (directionPanel left)) N m≤a.indices 177027
  queries : a.indices 177010+2*m≤a.indices 177011
  entry : ∀ j<m,(row j).Inputs (originalScene a left j) left
  spans : ∀ j<m,(row j).ReadSpans (originalScene a left j) left (a.indices 177011+2)
theorem FrozenSelectedPanel.inputs {N m : ℕ} {a : MachineState} {left : Bool} {row : ℕ→PaperRow N}
    (book : FrozenSelectedPanel a left row m) : SelectedScanInputs a left row m:=by
  refine ⟨book.dim,book.total,book.safe,book.room,?_⟩
  intro f j lt index frame
  obtain ⟨agreement,count,front,slot⟩:=selected_entry_agreement frame index lt book.queries book.safe book.room
  apply (book.entry j lt).from_prefix (book.spans j lt) agreement _ count front slot
  obtain ⟨_,_,_,start,_,_,_⟩:=allocated_target_layout (originalScene a left j)
  have cap:=(selected_scene_ports (atSelectedOrdinal a j) left).2.1
  have cap' : (originalScene a left j).indices 31=a.indices 177027:=cap.trans (ordinal_port a j 177027 (by decide))
  have room:=book.room;have safe:=book.safe;unfold panelOffset at room;rw [start,cap'];omega

theorem recover_all_selected_rows {N m : ℕ} (a : MachineState) (pc : a.pc=0) (left : Bool) (row : ℕ→PaperRow N)
    (n2 : 2≤N) (book : FrozenSelectedPanel a left row m) (zero : a.indices 143010=0) (one : a.indices 176997=1) :
    ∃ t f,execute (selectedRowScan left) t a=some f ∧ Halted (selectedRowScan left) f ∧
      t≤rowCostPrefix row (a.indices (sourcePort left 177016)) m+1 ∧ f.indices 143010=m ∧
      (∀ i<m,‖storedSelectedRow f (panelOffset (a.indices (directionPanel left)) N i) N-(row i).ideal‖≤1/(10000*(N:ℝ)^4)) ∧
      SelectedScanFrame a f left N m :=
  scan_selected_panel a pc left row n2 book.inputs zero one
end NLARootBatch.Packed
end
