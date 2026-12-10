module

public import SpectralRegularisation.Implementation.RootBatchReferenceTriangularHeadTailSquareWork
public import SpectralRegularisation.Implementation.RootBatchReferenceGramFourTailWork
public import SpectralRegularisation.Implementation.RootAssemblyQRPreviousGramWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open Matrix DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootMixedQR NLALocalIterationMixedMomentContraction
open scoped Matrix.Norms.L2Operator BigOperators
def subTail {n:ℕ}(d:ℕ)(R:CMatrix n):CMatrix (n-d):=fun i j=>R (lowSortedIndex d i) (lowSortedIndex d j)
theorem column_map_square {n m:ℕ}(R:Matrix (Fin n) (Fin m) ℂ)(x:Fin m→ℂ):
    ‖columnMap R (WithLp.toLp 2 x)‖^2=vectorSquare (fun i=>∑j,R i j*x j):=by
  rw [EuclideanSpace.norm_sq_eq]
  unfold vectorSquare
  apply Finset.sum_congr rfl;intro i _
  change ‖∑j,R i j*x j‖^2=Complex.normSq _
  exact Complex.sq_norm _
theorem tail_column_square_bound {n d:ℕ}(R:CMatrix n)(hd:d≤n)
    (col:∀j,∑i:Fin n,‖R i j‖^2≤16)(j:Fin (n-d)):
    ∑i:Fin (n-d),‖subTail d R i j‖^2≤16:=by
  have split:=split_fin_sum hd (fun i=>‖R i (lowSortedIndex d j)‖^2)
  have p:0≤∑i:Fin d,‖R ⟨i.val,i.isLt.trans_le hd⟩ (lowSortedIndex d j)‖^2:=by positivity
  have full:=col (lowSortedIndex d j)
  change (∑i:Fin (n-d),‖R (lowSortedIndex d i) (lowSortedIndex d j)‖^2)≤_
  linarith
theorem tail_operator_bound {n d:ℕ}(R:CMatrix n)(hd:d≤n)(col:∀j,∑i:Fin n,‖R i j‖^2≤16):
    ‖columnMap (subTail d R)‖≤4*Real.sqrt n:=by
  have fr:frobeniusSquared (subTail d R)≤(4*Real.sqrt n)^2:=by
    unfold frobeniusSquared
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑_j:Fin (n-d),(16:ℝ):=by apply Finset.sum_le_sum;intro j _;exact tail_column_square_bound R hd col j
      _ ≤ _:=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
        have le:((n-d:ℕ):ℝ)≤n:=by exact_mod_cast Nat.sub_le n d
        nlinarith
  have sq:=(operatorNorm_square_le_frobeniusSquared (subTail d R)).trans fr
  change ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (subTail d R)‖≤_
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp sq
theorem exact_head_tail_norm_square {n d:ℕ}(R Y:CMatrix n)(hd:d≤n)(tri:∀i j:Fin n,(j.val < i.val) → R i j=0)(j:Fin n):
    ‖columnMap R (WithLp.toLp 2 (fun i=>Y i j))‖^2=
      NLARootBatch.ExactHead.headSquares n d R Y hd j+‖columnMap (subTail d R) (WithLp.toLp 2 (fun i=>Y (lowSortedIndex d i) j))‖^2:=by
  rw [column_map_square,column_map_square]
  exact triangular_head_tail_square R Y hd tri j
end NLARootBatch.MomentGeometry
end
