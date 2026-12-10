module

public import SpectralRegularisation.Implementation.RootBatchTriangularPartitionWork
public import SpectralRegularisation.Implementation.RootBatchSelectedTargetEuclideanWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient
def finalBasisMatrix (N : ℕ) (basis : Bool→ℕ→ℕ→ℝ) : Matrix (Fin N) (Fin N) ℂ :=fun i j=>groupEntry basis i.val j.val
def mixedQRColumn {N : ℕ} (basis : Bool→ℕ→ℕ→ℝ) (R : Matrix (Fin N) (Fin N) ℂ) (j : Fin N) : EuclideanSpace ℂ (Fin N):=
  WithLp.toLp 2 (fun i : Fin N=>((finalBasisMatrix N basis)*R) i j)

/-- Equality of the exact vector represented by the physical group sums
and the columns of Q times R, with the actual initial accumulator zero. -/
theorem GroupPartition.represented {a : MachineState} {left : Bool} {N count : ℕ}
    {gs : ℕ→SelectedGroup} {q : ℕ→ℕ→ℕ} {R : Matrix (Fin N) (Fin N) ℂ} {y : Fin N→ℂ}
    (p : GroupPartition a left N count gs q R y) (basis : Bool→ℕ→ℕ→ℝ)
    (initial : ∀ i<N,complexWord a.memory (a.indices 132797+2*i)=0) :
    representedTarget a left N count gs q basis=∑ j : Fin N,y j • mixedQRColumn basis R j :=by
  classical
  ext i
  have coeff (k : Fin N) : targetReference a left gs q count k.val=∑ j : Fin N,R k j*y j:=by
    unfold targetReference;rw [initial k.val k.isLt,zero_add,p.sum k]
  change referenceDot basis (targetReference a left gs q count) N i.val=_
  rw [show referenceDot basis (targetReference a left gs q count) N i.val=
    ∑ k : Fin N,(finalBasisMatrix N basis) i k*targetReference a left gs q count k.val from by
      unfold referenceDot finalBasisMatrix;rw [←Fin.sum_univ_eq_sum_range]]
  simp_rw [coeff,Finset.mul_sum]
  rw [Finset.sum_comm]
  have coord (I : Finset (Fin N)) :
      (∑ j ∈ I,y j • mixedQRColumn basis R j) i=∑ j ∈ I,y j*((finalBasisMatrix N basis)*R) i j:=by
    induction I using Finset.induction_on with
    | empty => simp
    | insert x I hx ih =>
      rw [Finset.sum_insert hx,Finset.sum_insert hx,PiLp.add_apply,ih]
      rfl
  rw [coord]
  apply Finset.sum_congr rfl;intro j _
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k _;ring
end NLARootBatch.Packed
end
