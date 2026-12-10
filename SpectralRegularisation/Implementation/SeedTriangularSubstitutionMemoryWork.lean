module

public import SpectralRegularisation.Implementation.OrdinaryComplexDotExecutionWork
public import SpectralRegularisation.Implementation.ComplexSelectionMemoryWork

@[expose] public section

/-! Ordinary row-major meaning of the existing dot kernel used by
triangular substitution. All imported dot proofs receive zero repeated credit. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionMemory
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAComplexSelectionMemory
open scoped BigOperators

def rowDot (memory : ℕ → ℝ) (n matrix basis row column : ℕ) : ℂ :=
  ∑ k : Fin n,word memory matrix (row*n+k.val)*word memory basis (k.val*n+column)

theorem readComplex_shift (memory : ℕ → ℝ) (base offset j : ℕ) :
    readComplex memory (base+2*offset) j=word memory base (offset+j) := by
  apply Complex.ext <;> simp only [readComplex,word] <;> congr 1 <;> ring

theorem prefixValue_row (s : MachineState) (n matrix basis row column : ℕ)
    (hStride : s.indices 1=n) (hLeft : s.indices 15=matrix+2*(row*n))
    (hRight : s.indices 16=basis+2*column) :
    NLAOrdinaryComplexDotInvariant.prefixValue s n=rowDot s.memory n matrix basis row column := by
  unfold NLAOrdinaryComplexDotInvariant.prefixValue rowDot
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [hStride,hLeft,hRight,readComplex_shift]
  simp [Nat.add_comm,Nat.mul_comm]

theorem rowDot_memory_congr (n matrix basis row column : ℕ) (a b : ℕ → ℝ)
    (hT : ∀ k : Fin n,word a matrix (row*n+k.val)=word b matrix (row*n+k.val))
    (hS : ∀ k : Fin n,word a basis (k.val*n+column)=word b basis (k.val*n+column)) :
    rowDot a n matrix basis row column=rowDot b n matrix basis row column := by
  apply Finset.sum_congr rfl
  intro k hk
  rw [hT k,hS k]

end NLASeedTriangularSubstitutionMemory
end
