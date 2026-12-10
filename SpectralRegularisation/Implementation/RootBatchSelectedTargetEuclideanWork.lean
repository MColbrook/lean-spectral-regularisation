module

public import SpectralRegularisation.Implementation.RootBatchWholeSelectedTargetWork
public import SpectralRegularisation.Implementation.RootBatchReferenceColumnErrorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient

def recordedTarget (f : MachineState) (N : ℕ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N=>complexWord f.memory (f.indices 133016+2*i.val))

def representedTarget (a : MachineState) (left : Bool) (N count : ℕ) (gs : ℕ→SelectedGroup)
    (q : ℕ→ℕ→ℕ) (basis : Bool→ℕ→ℕ→ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N=>referenceDot basis (targetReference a left gs q count) N i.val)

theorem selected_target_euclidean (a : MachineState) (pc : a.pc=0) (N count b : ℕ) (N2 : 2≤N) (le : count≤N)
    (left : Bool) (gs : ℕ→SelectedGroup) (q : ℕ→ℕ→ℕ) (book : FrozenTargetGroups a N count left gs q)
    (zero : a.indices 133000=0) (num : a.indices 133002=count) (one : a.indices 133003=1)
    (qb : ℕ→ℕ) (basis : Bool→ℕ→ℕ→ℝ)
    (record : a.indices 133001+21*count+21≤a.indices 132797)
    (natural : ∀ x∈groupNaturalFields,a.memory (a.indices 133001+21*count+x.1)=(qb x.1:ℝ))
    (table : PendingThin (storedScene (groupAt a count) qb) N b N N basis)
    (cols : ∀ p,(storedScene (groupAt a count) qb).indices (columnPort p)+N≤a.indices 132797)
    (bias : ∀ p,(storedScene (groupAt a count) qb).indices (biasPort p)+N≤a.indices 132797)
    (amp : ∀ i<N,‖targetReference a left gs q count i‖≤3)
    (precision : Fin N→ℕ) (coordinates : Fin N→ℂ) (original approximant : Fin N→EuclideanSpace ℂ (Fin N))
    (budget : ∀ i,(2*N)^4≤2^(precision i)) (bound : ∀ i,‖coordinates i‖≤2*groupScale (precision i))
    (columns : ∀ i,‖approximant i-original i‖≤1/(groupScale (precision i))^8)
    (identify : representedTarget a left N count gs q basis=∑ i,coordinates i • approximant i) :
    ∃ t f,execute (evaluateTarget left) t a=some f ∧ Halted (evaluateTarget left) f ∧
      t≤groupClockPrefix gs q (a.indices 143000) count+(groupNaturalFields.map (fieldClock qb)).sum+basisProductCost N b+59 ∧
      f.indices 133016=a.indices 133011+4*(N+N) ∧ f.indices 31=f.indices 133016+2*N ∧
      ‖recordedTarget f N-(∑ i,coordinates i • original i)‖≤1/(10000*(N:ℝ)^4) ∧
      ‖recordedTarget f N-(∑ i,coordinates i • original i)‖<((N:ℝ)^3)⁻¹ ∧
      ∀ x,x<a.indices 133011 → (x<a.indices 132797 ∨ a.indices 132797+2*N≤x) → f.memory x=a.memory x :=by
  obtain ⟨t,f,run,halt,clock,out,top,accurate,old⟩:=evaluate_target_tables a pc N count b N2 le left gs q book zero num one qb basis
    record natural table cols bias amp
  have ref : ‖representedTarget a left N count gs q basis-∑ i,coordinates i • original i‖≤1/(20000*(N:ℝ)^4):=by
    rw [identify];exact reconstruction_from_column_errors N2 precision original approximant coordinates budget bound columns
  have error:=final_basis_l2 N2 (recordedTarget f N) (representedTarget a left N count gs q basis) (∑ i,coordinates i • original i)
    (fun i=>accurate i.val i.isLt) ref
  exact ⟨t,f,run,halt,clock,out,top,error.1,error.2,old⟩
end NLARootBatch.Packed
end
