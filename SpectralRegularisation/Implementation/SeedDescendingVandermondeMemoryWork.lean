module

public import SpectralRegularisation.Implementation.ComplexSelectionMemoryWork

@[expose] public section

/-! Row-major indexing for the actual descending Vandermonde writer.
Natural division and remainder occur only in this specification, never as
machine instructions or inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedDescendingVandermondeMemory
open NLAComplexSelectionMemory

def expectedWord (n nodes : ℕ) (memory : ℕ → ℝ) (t : ℕ) : ℂ :=
  word memory nodes (t % n)^(n-1-t/n)

theorem flatten_lt (n i j : ℕ) (hi : i < n) (hj : j < n) : i*n+j < n*n := by
  have hm:=Nat.mul_le_mul_right n (show i+1 ≤ n by omega)
  simp only [Nat.add_mul,Nat.one_mul] at hm
  omega

theorem flatten_div (n i j : ℕ) (hj : j < n) : (i*n+j)/n=i := by
  rw [Nat.mul_comm i n,Nat.mul_add_div (by omega : 0 < n) i j,
    Nat.div_eq_of_lt hj,Nat.add_zero]

theorem flatten_mod (n i j : ℕ) (hj : j < n) : (i*n+j)%n=j := by
  simp [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt hj]

theorem expectedWord_flatten (n nodes : ℕ) (memory : ℕ → ℝ) (i j : ℕ)
    (hj : j < n) : expectedWord n nodes memory (i*n+j)=word memory nodes j^(n-1-i) := by
  simp only [expectedWord,flatten_div n i j hj,flatten_mod n i j hj]

theorem source_word_preserved (initial final : ℕ → ℝ) (n nodes output j : ℕ)
    (hspan : nodes+2*n ≤ output) (hj : j < n)
    (hm : ∀ x,x < output ∨ output+2*(n*n) ≤ x → final x=initial x) :
    word final nodes j=word initial nodes j := by
  apply Complex.ext
  · exact hm _ (Or.inl (by omega))
  · exact hm _ (Or.inl (by omega))

end NLASeedDescendingVandermondeMemory
end
