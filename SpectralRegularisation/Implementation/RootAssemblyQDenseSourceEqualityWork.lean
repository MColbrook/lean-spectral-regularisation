module

public import SpectralRegularisation.Implementation.RootAssemblyQPairRecordsWork
public import SpectralRegularisation.Implementation.RootAssemblyQRPanelEstimatesWork
public import SpectralRegularisation.Implementation.RootAssemblyQRDenseUnitColumnsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.FinalQ
open DeterministicSpectralRegularisation NLARootMixedQR NLARootBatch.Packed NLAToomStridedGather

theorem plain_q_entries {n:ℕ} (a:MachineState) (side:Bool) (Q:CMatrix n)
    (read:∀ i j:Fin n,bankEntry a (qPort side) n j.val i.val=Q i j) (unit:UnitColumns Q):
    (∀ i<n,∀ j<n,‖plainQ a side n i j‖≤1) ∧
    ∀ i j:Fin n,plainQ a side n i.val j.val=Q i j := by
  have eq(i j:Fin n):plainQ a side n i.val j.val=Q i j:=read i j
  exact ⟨fun i hi j hj=>by rw [eq (⟨i,hi⟩:Fin n) (⟨j,hj⟩:Fin n)];exact unit _ _,eq⟩

theorem tail_basis_is_q {n:ℕ} (mat : ℕ→ℕ→ℂ) (Q:CMatrix n) (eq:∀ i j:Fin n,mat i.val j.val=Q i j) :
    finalBasisMatrix n (fun p i j=>complexPlane p (mat i j))=Q := by
  ext i j : 1
  change (⟨(mat i.val j.val).re,(mat i.val j.val).im⟩:ℂ)=Q i j
  exact eq i j
end NLARootBatch.FinalQ
end
