module

public import SpectralRegularisation.Implementation.RootBatchQRStoredProductWork
public import SpectralRegularisation.Implementation.RootBatchQRTableFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient NLARealRegisterFrames
def qrMatVec {rows w : ℕ} (A : Matrix (Fin rows) (Fin w) ℂ) (x : EuclideanSpace ℂ (Fin w)) : EuclideanSpace ℂ (Fin rows):=
  WithLp.toLp 2 (A *ᵥ (fun i=>x i))
theorem qr_input_matrix {rows w : ℕ} (a : MachineState) (mat : Bool→ℕ→ℕ→ℝ) (A : Matrix (Fin rows) (Fin w) ℂ)
    (table : ∀ i j,groupEntry mat i.val j.val=A i j) :
    qrInputProduct a rows w mat=qrMatVec A (qrWords a (a.indices 178120) w):=by
  ext i
  change (∑ k∈Finset.range w,groupEntry mat i.val k*complexWord a.memory (a.indices 178120+2*k))=_
  rw [←Fin.sum_univ_eq_sum_range]
  change _=∑ k : Fin w,A i k*complexWord a.memory (a.indices 178120+2*k.val)
  apply Finset.sum_congr rfl;intro k _;rw [table i k]
theorem qr_product_index_frame (adj : Bool) {a f : MachineState} {t : ℕ}
    (run : execute (qrOneProduct adj) t a=some f) :
    ∀ k,178100≤k → k≠178121 → f.indices k=a.indices k:=by
  have check : (qrOneProduct adj).all (fun op=>match op.indexDestination with
    | none=>true | some k=>decide (k<178100 ∨ k=178121))=true:=by cases adj <;> decide +kernel
  intro k hk ne;apply execute_keeps_index _ _ _ _ _ _ run
  unfold programKeepsIndex;apply List.all_eq_true.mpr;intro op hop
  apply decide_eq_true;intro eq;have allowed:=List.all_eq_true.mp check op hop
  simp [eq] at allowed;omega
theorem qr_product_real_frame (adj : Bool) {a f : MachineState} {t : ℕ}
    (run : execute (qrOneProduct adj) t a=some f) :
    ∀ k,178100≤k → f.registers k=a.registers k:=by
  apply execute_keeps_large_reals _ _ _ _ _ _ run
  cases adj <;> unfold programRealWritesBelow <;> decide +kernel
theorem qr_frame_after_product (adj : Bool) {a f : MachineState} {t : ℕ}
    (run : execute (qrOneProduct adj) t a=some f) (front : a.indices 31≤f.indices 31)
    (kept : ∀ x,x<a.indices 31 → f.memory x=a.memory x):QRTableFrame a f:=
  ⟨front,kept,fun k hi _ _ ne=>qr_product_index_frame adj run k hi ne,qr_product_real_frame adj run⟩
end NLARootBatch.Packed
end
