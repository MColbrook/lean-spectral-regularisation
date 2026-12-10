module

public import SpectralRegularisation.Implementation.RootBatchQRProductMatrixWork
public import SpectralRegularisation.Implementation.RootBatchQRProductGrowthWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 9000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient
theorem qr_product_operator {N j b : ℕ} (a : MachineState) (pc : a.pc=0) (adj : Bool) (mat : Bool→ℕ→ℕ→ℝ)
    (A : Matrix (Fin (if adj then j else N)) (Fin (if adj then N else j)) ℂ)
    (table : ∀ i j,groupEntry mat i.val j.val=A i j)
    (src : QRTableSource a adj N j b mat) (span : a.indices 178120+2*(if adj then N else j)≤a.indices 31)
    (norm : ‖qrWords a (a.indices 178120) (if adj then N else j)‖≤256) :
    let w:=if adj then N else j
    let rows:=if adj then j else N
    ∃ t f,execute (qrOneProduct adj) t a=some f ∧ Halted (qrOneProduct adj) f ∧
      t≤13000*(N+1)*(b+1) ∧ f.indices 178121=a.indices 31+4*(w+rows) ∧ f.indices 31=f.indices 178121+2*rows ∧
      ‖qrWords f (f.indices 178121) rows-qrMatVec A (qrWords a (a.indices 178120) w)‖≤(groupScale b)⁻¹^20 ∧
      QRTableFrame a f ∧ ∀ k,178100≤k → k≠178121 → f.indices k=a.indices k:=by
  intro w rows
  obtain ⟨t,f,go,hs,time,ptr,front,err,kept⟩:=qr_stored_product a pc adj mat src span (qr_amp_intermediate src.positive src.budget norm)
  rw [qr_input_matrix a mat A table] at err
  have frm:=qr_frame_after_product adj go (by rw [front,ptr];omega) kept
  refine ⟨t,f,go,hs,?_,ptr,front,err,frm,qr_product_index_frame adj go⟩
  have x : w≤N:=by cases adj <;> simp [w,src.small]
  have y : rows≤N:=by cases adj <;> simp [rows,src.small]
  change t≤4*(w*(7*(26*(8*b))+37)+rows*(7*(26*(8*b))+27)+34)+30*rows+28 at time
  refine time.trans ?_
  calc _ ≤ 4*(N*(7*(26*(8*b))+37)+N*(7*(26*(8*b))+27)+34)+30*N+28:=by gcongr
       _ ≤ _:=by ring_nf;omega
end NLARootBatch.Packed
end
