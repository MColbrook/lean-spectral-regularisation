module

public import SpectralRegularisation.Implementation.IndividualCoordinateFloorWork
public import SpectralRegularisation.Implementation.RootSeedPrefixEigenvectorsWork

@[expose] public section

/-! Physical real-word Frobenius accounting. The range partition proof
is attributed to PolynomialTallSkinnyAlgebraWork.sum_range_blocks and
DenseSkinnyBlockSumWork.sum_range_blocks; no algorithm is inferred from
that elementary reused identity. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualCoordinateThreshold
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLAIndividualCoordinateAdjustment NLARootSeedPrefixEigenvectors
open scoped BigOperators Matrix.Norms.L2Operator

def scanValue (initial : MachineState) (count : ℕ) : ℝ :=
  ∑ j∈Finset.range count,((initial.memory (initial.indices 110001+j))^2+
    (initial.memory (initial.indices 110002+j))^2)

theorem sum_range_blocks {A : Type*} [AddCommMonoid A] (width blocks : ℕ) (f : ℕ → A) :
    (∑ k∈Finset.range (blocks*width),f k)=
      ∑ block∈Finset.range blocks,∑ k∈Finset.range width,f (block*width+k) := by
  induction blocks with
  | zero => simp
  | succ blocks ih => rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]

theorem sum_interleaved {A : Type*} [AddCommMonoid A] (count : ℕ) (f : ℕ → A) :
    (∑ j∈Finset.range (2*count),f j)=∑ j∈Finset.range count,(f (2*j)+f (2*j+1)) := by
  rw [show 2*count=count*2 by omega,sum_range_blocks 2 count]
  apply Finset.sum_congr rfl
  intro j _
  simp [Finset.sum_range_succ,Nat.mul_comm]

theorem frobenius_words (n base : ℕ) (memory : ℕ → ℝ) :
    (∑ j∈Finset.range (2*(n*n)),(memory (base+j))^2)=frobeniusSquared (readMatrix memory base n) := by
  rw [sum_interleaved (n*n)]
  rw [sum_range_blocks n n]
  rw [Finset.sum_range]
  simp_rw [Finset.sum_range]
  unfold frobeniusSquared
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [NLARootSeedDualRowsMeaning.readMatrix_entry,←Complex.normSq_eq_norm_sq]
  simp only [NLAPolynomialDegree.readComplex,Complex.normSq_apply]
  ring

theorem scanValue_nonneg (initial : MachineState) (count : ℕ) : 0 ≤ scanValue initial count := by
  exact Finset.sum_nonneg (fun _ _=>add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem scanValue_succ (initial : MachineState) (count : ℕ) :
    scanValue initial (count+1)=scanValue initial count+
      (initial.memory (initial.indices 110001+count))^2+
      (initial.memory (initial.indices 110002+count))^2 := by
  simp only [scanValue,Finset.sum_range_succ]
  ring

theorem scanValue_complete (initial : MachineState) :
    scanValue initial (2*(initial.indices 110000)^2)=
      frobeniusSquared (readMatrix initial.memory (initial.indices 110001) (initial.indices 110000))+
      frobeniusSquared (readMatrix initial.memory (initial.indices 110002) (initial.indices 110000)) := by
  unfold scanValue
  rw [Finset.sum_add_distrib]
  rw [pow_two (initial.indices 110000)]
  rw [frobenius_words,frobenius_words]

end NLAIndividualCoordinateThreshold
end
