module

public import SpectralRegularisation.Implementation.RootBatchQRExtendedColumnRebindWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation

/-- A single physical bank represents both the stored matrix and its adjoint at the stated precision. -/
def MatchedQRBank {N j : ℕ} (s : MachineState) (b : ℕ) (Q : Matrix (Fin N) (Fin j) ℂ) : Prop:=
  ∃ mat : Bool→Bool→ℕ→ℕ→ℝ,(∀ adj,QRTableSource s adj N j b (mat adj)) ∧
    (∀ i k,groupEntry (mat false) i.val k.val=Q i k) ∧
    ∀ i k,groupEntry (mat true) i.val k.val=Qᴴ i k

end NLARootBatch.Packed
end
