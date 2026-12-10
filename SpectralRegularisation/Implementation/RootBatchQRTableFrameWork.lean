module

public import SpectralRegularisation.Implementation.RootBatchQRCallSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
structure QRTableFrame (a f : MachineState) : Prop where
  frontier : a.indices 31≤f.indices 31
  oldmem : ∀ x,x<a.indices 31 → f.memory x=a.memory x
  indices : ∀ k,178100≤k → k<178150 → k≠178120 → k≠178121 → f.indices k=a.indices k
  reals : ∀ k,178100≤k → f.registers k=a.registers k
theorem QRTableFrame.trans {a f g : MachineState} (h : QRTableFrame a f) (k : QRTableFrame f g) : QRTableFrame a g:=
  ⟨h.frontier.trans k.frontier,fun x hx=>(k.oldmem x (hx.trans_le h.frontier)).trans (h.oldmem x hx),
  fun i hi lt u v=>(k.indices i hi lt u v).trans (h.indices i hi lt u v),fun i hi=>(k.reals i hi).trans (h.reals i hi)⟩
theorem QRTableSource.transport {a f : MachineState} {adj : Bool} {N j b : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (h : QRTableSource a adj N j b mat) (frame : QRTableFrame a f) : QRTableSource f adj N j b mat:=by
  have col (p : Bool) : f.indices (qrMatrixPort adj (if p then 1 else 0))=a.indices (qrMatrixPort adj (if p then 1 else 0)):=by
    apply frame.indices <;> cases adj <;> cases p <;> decide
  have bias (p : Bool) : f.indices (qrMatrixPort adj (if p then 3 else 2))=a.indices (qrMatrixPort adj (if p then 3 else 2)):=by
    apply frame.indices <;> cases adj <;> cases p <;> decide
  refine ⟨(frame.indices _ (by decide) (by decide) (by decide) (by decide)).trans h.dim,
    (frame.indices _ (by decide) (by decide) (by decide) (by decide)).trans h.rank,h.small,h.positive,h.budget,
    (frame.indices _ (by decide) (by decide) (by decide) (by decide)).trans h.bits,
    (frame.reals _ (by decide)).trans h.mesh,(frame.reals _ (by decide)).trans h.shift,(frame.reals _ (by decide)).trans h.radix,
    (frame.reals _ (by cases adj <;> decide)).trans h.power,h.entries,?_,?_,?_⟩
  · intro p;rw [col];exact (h.cols p).trans frame.frontier
  · intro p;rw [bias];exact (h.biases p).trans frame.frontier
  · intro p;rw [col,bias];exact (h.stored p).transport _ (h.cols p) (h.biases p) frame.oldmem
end NLARootBatch.Packed
end
