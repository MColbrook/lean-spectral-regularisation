module

public import SpectralRegularisation.Implementation.RootBatchPhysicalSourceRowWork
public import SpectralRegularisation.Implementation.RootBatchSelectedRowMetadataWork
public import SpectralRegularisation.Implementation.RootBatchPanelPrefixFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode NLARootBatch.Gather
def selectedRowScan (left : Bool):=code 143010 177004 176997 (recoverSourceRow left)
def rowCostPrefix {N : ℕ} (row : ℕ→PaperRow N) (r j : ℕ):=∑ i∈Finset.range j,((row i).cost r+2)
structure SelectedScanFrame (a s : MachineState) (left : Bool) (N j : ℕ) : Prop where
  metadata : ∀ k,selectedPersistent k=true → k≠143010 → s.indices k=a.indices k
  inactive : s.indices (selectedPanel (!left))=a.indices (selectedPanel (!left))
  words : ∀ x,x<a.indices 177027 → (x<a.indices 177011 ∨ a.indices 177011+2≤x) →
    (x<a.indices (directionPanel left) ∨ panelOffset (a.indices (directionPanel left)) N j≤x) → s.memory x=a.memory x
structure SelectedScanProgress {N : ℕ} (a s : MachineState) (left : Bool) (row : ℕ→PaperRow N) (j : ℕ) : Prop where
  frame : SelectedScanFrame a s left N j
  rows : ∀ i<j,‖storedSelectedRow s (panelOffset (a.indices (directionPanel left)) N i) N-(row i).ideal‖≤1/(10000*(N:ℝ)^4)
structure SelectedScanInputs {N : ℕ} (a : MachineState) (left : Bool) (row : ℕ→PaperRow N) (m : ℕ) : Prop where
  dim : a.indices 177003=N
  total : a.indices 177004=m
  safe : a.indices 177011+2≤a.indices (directionPanel left)
  room : panelOffset (a.indices (directionPanel left)) N m≤a.indices 177027
  inputs : ∀ s j,j<m → s.indices 143010=j → SelectedScanFrame a s left N j → (row j).Inputs (selectedSceneInput s left) left

theorem next_selected_row {N m j : ℕ} {a s : MachineState} {left : Bool} {row : ℕ→PaperRow N}
    (valid : SelectedScanInputs a left row m) (n2 : 2≤N) (lt : j<m)
    (ix : s.indices 143010=j) (amount : s.indices 177004=m) (unit : s.indices 176997=1) (cur : SelectedScanProgress a s left row j) :
    ∃ t f,execute (selectedRowScan left) t {s with pc:=1}=some f ∧
      rowCostPrefix row (a.indices (sourcePort left 177016)) j+t+2≤rowCostPrefix row (a.indices (sourcePort left 177016)) (j+1) ∧
      (selectedRowScan left)[f.pc]?=some (.indexAdd 143010 143010 176997 0) ∧
      f.indices 143010=j ∧ f.indices 177004=m ∧ f.indices 176997=1 ∧
      SelectedScanProgress a (countedLoopBump f 143010 176997 0) left row (j+1) :=by
  let c:={s with pc:=0}
  have fr : SelectedScanFrame a c left N j:=⟨cur.frame.metadata,cur.frame.inactive,cur.frame.words⟩
  have dim : c.indices 177003=N:=(fr.metadata _ (by decide) (by decide)).trans valid.dim
  have cnode:=fr.metadata 177011 (by decide) (by decide)
  have cend:=fr.metadata 177027 (by decide) (by decide)
  have panel : c.indices (directionPanel left)=a.indices (directionPanel left):=fr.metadata _ (by cases left <;> decide) (by cases left <;> decide)
  have cw : c.indices (sourcePort left 177016)=a.indices (sourcePort left 177016):=
    fr.metadata _ (by cases left <;> decide) (by cases left <;> decide)
  have pos : sourceRowSlot c left=panelOffset (a.indices (directionPanel left)) N j:=by
    unfold sourceRowSlot panelOffset;rw [panel,dim,show c.indices 143010=j from ix]
  obtain ⟨u,g,ex,hg,time,err,frame,_⟩:=(row j).recover n2 c rfl left dim (valid.inputs c j lt ix fr)
  obtain ⟨go,stop⟩:=kernel_execute 143010 177004 176997 (recoverSourceRow left) {s with pc:=1} g rfl u ex hg
  have hi:=selected_row_frame left ex
  rw [pos] at err frame
  rw [cend,cnode] at frame
  have here:=(panelOffset_mono (a.indices (directionPanel left)) N lt.le).trans valid.room
  have suc:=panelOffset_succ (a.indices (directionPanel left)) N j
  refine ⟨_,_,go,?_,stop,(hi 143010 (by decide)).trans ix,(hi 177004 (by decide)).trans amount,(hi 176997 (by decide)).trans unit,
    ⟨⟨?_,?_,?_⟩,?_⟩⟩
  · rw [cw] at time;unfold rowCostPrefix;rw [Finset.sum_range_succ];omega
  · intro k hk ne
    simpa [countedLoopBump,relocateState,Function.update_of_ne ne] using (hi k hk).trans (fr.metadata k hk ne)
  · have ne : selectedPanel (!left)≠143010:=by cases left <;> decide
    simpa [countedLoopBump,relocateState,Function.update_of_ne ne] using (inactive_compact_panel left ex).trans cur.frame.inactive
  · intro x hx node outside
    have bot : a.indices (directionPanel left)≤panelOffset (a.indices (directionPanel left)) N j:=by unfold panelOffset;omega
    have now : x<panelOffset (a.indices (directionPanel left)) N j ∨ panelOffset (a.indices (directionPanel left)) N j+2*N≤x:=by rcases outside with lt|gt <;> omega
    have was : x<a.indices (directionPanel left) ∨ panelOffset (a.indices (directionPanel left)) N j≤x:=by rcases outside with lt|gt <;> omega
    exact (frame x hx node now).trans (fr.words x hx node was)
  · intro i ilt
    change ‖storedSelectedRow g _ N-_‖≤_
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ilt) with eq|prior
    · subst i;exact err
    · rw [stored_panel_row_frame c g prior here valid.safe frame]
      exact cur.rows i prior
end NLARootBatch.Packed
end
