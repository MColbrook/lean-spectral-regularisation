module

public import SpectralRegularisation.Implementation.RootBatchSaveSelectedDirectionWork
public import SpectralRegularisation.Implementation.RootBatchSelectedTargetEuclideanWork
public import SpectralRegularisation.Implementation.RootBatchProduceSelectedRowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient
def panelOffset (B N j : ℕ):=B+2*(j*N)
theorem panelOffset_succ (B N j : ℕ):panelOffset B N (j+1)=panelOffset B N j+2*N:=by unfold panelOffset;ring
theorem panelOffset_mono (B N : ℕ) {i j : ℕ} (h : i≤j):panelOffset B N i≤panelOffset B N j:=by
  unfold panelOffset;gcongr
theorem panelOffset_separate (B N : ℕ) {i j : ℕ} (h : i<j):panelOffset B N i+2*N≤panelOffset B N j:=by
  rw [←panelOffset_succ];exact panelOffset_mono _ _ h
theorem stored_panel_row_frame {N B i j scratch node : ℕ} (s f : MachineState)
    (less : i<j) (room : panelOffset B N j≤scratch) (safe : node+2≤B)
    (frame : ∀ x,x<scratch → (x<node ∨ node+2≤x) →
      (x<panelOffset B N j ∨ panelOffset B N j+2*N≤x) → f.memory x=s.memory x) :
    storedSelectedRow f (panelOffset B N i) N=storedSelectedRow s (panelOffset B N i) N:=by
  have sep:=panelOffset_separate B N less
  have lo : B≤panelOffset B N i:=by unfold panelOffset;omega
  ext k
  change complexWord f.memory (panelOffset B N i+2*k.val)=complexWord s.memory (panelOffset B N i+2*k.val)
  apply Complex.ext
  · apply frame <;> first | omega | exact Or.inr (by omega) | exact Or.inl (by omega)
  · apply frame <;> first | omega | exact Or.inr (by omega) | exact Or.inl (by omega)
end NLARootBatch.Packed
end
