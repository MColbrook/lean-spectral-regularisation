module

public import SpectralRegularisation.Implementation.RootBatchFormThinCoordinatesWork
public import SpectralRegularisation.Implementation.RootBatchPreparedGroupRowFactsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLAPolynomialDegree

/-- The mathematically exact factorization behind the two physical paths.
The raw coefficient index spans the original update rank, while the packed
coefficient index spans the potentially smaller thin rank. -/
theorem rectangular_thin_numerator (r w : ℕ) (u : ℕ→ℂ) (H : ℕ→ℕ→ℂ) (A c d : ℕ→ℂ)
    (factor : ∀ j<r,A j=∑ k∈Finset.range w,u k*H k j)
    (prod : ∀ k<w,d k=∑ j∈Finset.range r,H k j*c j) :
    ∑ j∈Finset.range r,A j*c j=∑ k∈Finset.range w,u k*d k := by
  calc
    _ = ∑ j∈Finset.range r,∑ k∈Finset.range w,u k*(H k j*c j) := by
      apply Finset.sum_congr rfl;intro j hj
      rw [factor j (Finset.mem_range.mp hj),Finset.sum_mul]
      apply Finset.sum_congr rfl;intro k hk;ring
    _ = ∑ k∈Finset.range w,∑ j∈Finset.range r,u k*(H k j*c j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl;intro k hk
      rw [prod k (Finset.mem_range.mp hk),Finset.mul_sum]

def compactValue (a : MachineState) (left : Bool) (j : ℕ) :=
  NLAPolynomialDegree.readComplex a.memory (compactRowBase a left) j

def thinFactorWord (a : MachineState) (i j : ℕ) :=
  NLAPolynomialDegree.readComplex a.memory (a.indices 132780) (i*a.indices 143000+j)

theorem contiguous_split_input (a : MachineState) (j : ℕ)
    (imag : a.indices 132712=a.indices 132711+1) (stride : a.indices 132704=2) :
    (⟨rawComponent a false j,rawComponent a true j⟩:ℂ)=NLAPolynomialDegree.readComplex a.memory (a.indices 132711) j := by
  apply Complex.ext <;> simp [rawComponent,vectorPort,
    stride,imag,NLAPolynomialDegree.readComplex] <;> congr 1 <;> omega

/-- Both numerators agree when the exceptional row reads the exact original
matrix and the packed row reads the outcome of the thin-factor multiplication. -/
theorem original_and_thin_numerators {a f : MachineState} (left : Bool) {mat : Bool→ℕ→ℕ→ℝ}
    (i w : ℕ) (width : f.indices 132755=a.indices 143000)
    (stride : f.indices 132757=1) (ptr : f.indices 132756=compactRowBase a left)
    (imag : f.indices 132712=f.indices 132711+1) (step : f.indices 132704=2)
    (pres : ∀ j<a.indices 143000,NLAPolynomialDegree.readComplex f.memory (compactRowBase a left) j=compactValue a left j)
    (factors : ∀ j<a.indices 143000,NLAPolynomialDegree.readComplex f.memory (exactRowAddr (rowSnapshot f i)) j=
      ∑ k∈Finset.range w,(⟨mat false i k,mat true i k⟩:ℂ)*thinFactorWord a k j)
    (formed : ∀ k<w,NLAPolynomialDegree.readComplex f.memory (f.indices 132711) k=transformedCoeff a left k) :
    nearRowSum (rowSnapshot f i)=trueComplexProduct f w mat i := by
  have q:=(rectangular_thin_numerator (a.indices 143000) w (fun k=>(⟨mat false i k,mat true i k⟩:ℂ))
    (thinFactorWord a) (fun j=>NLAPolynomialDegree.readComplex f.memory (exactRowAddr (rowSnapshot f i)) j)
    (compactValue a left) (fun k=>(⟨rawComponent f false k,rawComponent f true k⟩:ℂ))
    factors (fun k kh=>(contiguous_split_input f k imag step).trans (formed k kh)))
  unfold nearRowSum trueComplexProduct
  simp only [rowSnapshot,Function.update_of_ne (by decide : (132755:ℕ)≠132752),
    Function.update_of_ne (by decide : (132756:ℕ)≠132752),Function.update_of_ne (by decide : (132757:ℕ)≠132752),width,stride,ptr,one_mul]
  apply Eq.trans _ q;apply Finset.sum_congr rfl
  intro j hj;exact congrArg (NLAPolynomialDegree.readComplex f.memory (exactRowAddr (rowSnapshot f i)) j * ·) (pres j (Finset.mem_range.mp hj))
end NLARootBatch.Packed
end
