module

public import SpectralRegularisation.Implementation.RootBatchInitializedQRPanelWork
public import SpectralRegularisation.Implementation.RootBatchQRGramPrecisionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient
open scoped Matrix.Norms.L2Operator
theorem panel_from_columnwise_qr (a : MachineState) (pc : a.pc=0) (N count b : ℕ) (N2 : 2≤N)
    (dim : a.indices 0=N) (cnt : a.indices 133002=count) (left : Bool) (gs : ℕ→SelectedGroup) (q : ℕ→ℕ→ℕ)
    (qb : ℕ→ℕ) (basis : Bool→ℕ→ℕ→ℝ) (precision : Fin N→ℕ) (coordinates : Fin N→ℂ)
    (original : Fin N→EuclideanSpace ℂ (Fin N)) (R : Matrix (Fin N) (Fin N) ℂ)
    (book : FrozenTargetGroups (allocatedTarget a) N count left gs q)
    (record : (allocatedTarget a).indices 133001+21*count+21≤a.indices 31)
    (natural : ∀ x∈groupNaturalFields,(allocatedTarget a).memory ((allocatedTarget a).indices 133001+21*count+x.1)=(qb x.1:ℝ))
    (table : PendingThin (storedScene (groupAt (allocatedTarget a) count) qb) N b N N basis)
    (cols : ∀ p,(storedScene (groupAt (allocatedTarget a) count) qb).indices (columnPort p)+N≤a.indices 31)
    (bias : ∀ p,(storedScene (groupAt (allocatedTarget a) count) qb).indices (biasPort p)+N≤a.indices 31)
    (part : GroupPartition (allocatedTarget a) left N count gs q R coordinates)
    (occupied : ∀ j : Fin count,1≤(gs j.val).size) (budget : ∀ i,(2*N)^4≤2^(precision i))
    (bound : ∀ i,‖coordinates i‖≤2*groupScale (precision i))
    (columns : ∀ i,‖mixedQRColumn basis R i-original i‖≤1/(groupScale (precision i))^8)
    (normed : ‖∑ i,coordinates i • original i‖≤2)
    (gram : ∀ i j,i≤j → ‖((finalBasisMatrix N basis)ᴴ*(finalBasisMatrix N basis)-1) i j‖≤1/(groupScale (precision j))^2)
    (panel : directionSlot (allocatedTarget a) left+2*N≤a.indices 31) :
    ∃ t f,execute (initializedQRRow left) t a=some f ∧ Halted (initializedQRRow left) f ∧
      t≤groupClockPrefix gs q (a.indices 143000) count+(groupNaturalFields.map (fieldClock qb)).sum+basisProductCost N b+20*N+101 ∧
      ‖storedSelectedRow f (directionSlot (allocatedTarget a) left) N-(∑ i,coordinates i • original i)‖≤1/(10000*(N:ℝ)^4) ∧
      ‖storedSelectedRow f (directionSlot (allocatedTarget a) left) N-(∑ i,coordinates i • original i)‖<((N:ℝ)^3)⁻¹ ∧
      (∀ x,x<a.indices 31 → (x<directionSlot (allocatedTarget a) left ∨ directionSlot (allocatedTarget a) left+2*N≤x) → f.memory x=a.memory x) ∧
      f.indices 31=a.indices 31+12*N :=by
  exact initialized_qr_row a pc N count b N2 dim cnt left gs q qb basis precision coordinates original R book record natural
    table cols bias part occupied budget bound columns normed (mixed_qr_well (by omega) _ _ _ _ _ precision budget gram) panel
end NLARootBatch.Packed
end
