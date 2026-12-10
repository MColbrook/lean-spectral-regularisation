module

public import SpectralRegularisation.Implementation.RootBatchSelectedScanStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode NLARootBatch.Gather
theorem scan_selected_panel {N m : ℕ} (a : MachineState) (pc : a.pc=0) (left : Bool) (row : ℕ→PaperRow N)
    (n2 : 2≤N) (valid : SelectedScanInputs a left row m) (start : a.indices 143010=0) (unit : a.indices 176997=1) :
    ∃ t f,execute (selectedRowScan left) t a=some f ∧ Halted (selectedRowScan left) f ∧
      t≤rowCostPrefix row (a.indices (sourcePort left 177016)) m+1 ∧ f.indices 143010=m ∧
      (∀ i<m,‖storedSelectedRow f (panelOffset (a.indices (directionPanel left)) N i) N-(row i).ideal‖≤1/(10000*(N:ℝ)^4)) ∧
      SelectedScanFrame a f left N m :=by
  have init : SelectedScanProgress a a left row 0:=⟨⟨fun _ _ _=>rfl,rfl,fun _ _ _ _=>rfl⟩,fun _ hi=>by omega⟩
  have body (j : ℕ) (s : MachineState) (lt : j<m) (_ : s.pc=0) (ix : s.indices 143010=j)
      (ct : s.indices 177004=m) (one : s.indices 176997=1) (cur : SelectedScanProgress a s left row j):=
    next_selected_row valid n2 lt ix ct one cur
  obtain ⟨t,f,run,stop,index,_,_,cur,time⟩:=counted_by_cost (selectedRowScan left) 143010 177004 176997
    0 1 ((recoverSourceRow left).length+1) m (rowCostPrefix row (a.indices (sourcePort left 177016)))
    (by decide) (by decide) (guard_at ..) (fun j s=>SelectedScanProgress a s left row j) body m 0 a (by omega) pc start valid.total unit init
  exact ⟨t,f,run,code_halted _ _ _ _ _ stop,by simpa [rowCostPrefix] using time,index,cur.rows,⟨cur.frame.metadata,cur.frame.inactive,cur.frame.words⟩⟩
end NLARootBatch.Packed
end
