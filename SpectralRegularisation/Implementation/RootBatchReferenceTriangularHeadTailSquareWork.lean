module

public import SpectralRegularisation.Implementation.RootBatchReferenceMeasuredHeadTailScalarWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentLowNumeratorLoadWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open Matrix DeterministicSpectralRegularisation NLARootBatch.MomentConstruction
open scoped BigOperators
theorem split_fin_sum {α:Type*}[AddCommMonoid α]{n d:ℕ}(hd:d≤n)(f:Fin n→α):
    (∑i,f i)=(∑i:Fin d,f ⟨i.val,i.isLt.trans_le hd⟩)+∑j:Fin (n-d),f (lowSortedIndex d j):=by
  classical
  let F:ℕ→α:=fun j=>if hj:j<n then f ⟨j,hj⟩ else 0
  have whole:(∑i:Fin n,f i)=∑j∈Finset.range n,F j:=by
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl;intro i _;simp [F,i.isLt]
  have first:(∑i:Fin d,f ⟨i.val,i.isLt.trans_le hd⟩)=∑j∈Finset.range d,F j:=by
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl;intro i _;simp [F,i.isLt.trans_le hd]
  have last:(∑i:Fin (n-d),f (lowSortedIndex d i))=∑j∈Finset.range (n-d),F (d+j):=by
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl;intro i _
    have lo:d+i.val<n:=by have:=i.isLt;omega
    simp [F,lo,lowSortedIndex]
  rw [whole,first,last,←Finset.sum_range_add]
  rw [show d+(n-d)=n by omega]
theorem triangular_tail_coordinates {n d:ℕ}(R:CMatrix n)(y:Fin n→ℂ)(hd:d≤n)
    (triangle:∀ (i j : Fin n), (j.val < i.val) → R i j=0)(i:Fin (n-d)):
    (∑j:Fin n,R (lowSortedIndex d i) j*y j)=∑j:Fin (n-d),R (lowSortedIndex d i) (lowSortedIndex d j)*y (lowSortedIndex d j):=by
  rw [split_fin_sum hd (fun j=>R (lowSortedIndex d i) j*y j)]
  have zero:(∑j:Fin d,R (lowSortedIndex d i) ⟨j.val,j.isLt.trans_le hd⟩*y ⟨j.val,j.isLt.trans_le hd⟩)=0:=by
    apply Finset.sum_eq_zero;intro j _
    have le:(⟨j.val,j.isLt.trans_le hd⟩:Fin n)<lowSortedIndex d i:=by
      change j.val<d+i.val;have:=j.isLt;omega
    rw [triangle _ _ le,zero_mul]
  rw [zero,zero_add]
theorem triangular_head_tail_square {n d:ℕ}(R:CMatrix n)(Y:CMatrix n)(hd:d≤n)
    (triangle:∀ (i j : Fin n), (j.val < i.val) → R i j=0)(target:Fin n):
    (∑i:Fin n,Complex.normSq ((R*Y) i target))=
      NLARootBatch.ExactHead.headSquares n d R Y hd target+
      ∑i:Fin (n-d),Complex.normSq (∑j:Fin (n-d),R (lowSortedIndex d i) (lowSortedIndex d j)*Y (lowSortedIndex d j) target):=by
  rw [split_fin_sum hd (fun i=>Complex.normSq ((R*Y) i target))]
  congr 1
  apply Finset.sum_congr rfl;intro i _
  rw [Matrix.mul_apply,triangular_tail_coordinates R (fun j=>Y j target) hd triangle i]
end NLARootBatch.MomentGeometry
end
