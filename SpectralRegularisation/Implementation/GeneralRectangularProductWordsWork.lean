module

public import SpectralRegularisation.Implementation.OrdinaryComplexDotExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAGeneralRectangularProductWords
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAOrdinaryComplexDotInvariant

def entryValue (memory : ℕ→ℝ) (n k K L row col : ℕ) : ℂ :=
  ∑ i ∈ Finset.range k, readComplex memory K (row*k+i) *
    readComplex memory L (i*n+col)

theorem read_prefix (memory original : ℕ→ℝ) (B ptr i : ℕ)
    (h : ∀x, x < B → memory x=original x) (hi : ptr+2*i+2≤B) :
    readComplex memory ptr i=readComplex original ptr i := by
  apply Complex.ext
  · exact h (ptr+2*i) (by omega)
  · exact h (ptr+2*i+1) (by omega)

theorem read_shift (memory : ℕ→ℝ) (ptr a i : ℕ) :
    readComplex memory (ptr+2*a) i=readComplex memory ptr (a+i) := by
  apply Complex.ext <;> simp [readComplex,Nat.mul_add,Nat.add_assoc]

theorem left_end (K m k row i : ℕ) (hr : row < m) (hi : i < k) :
    K+2*(row*k+i)+2≤K+2*m*k := by nlinarith

theorem right_end (L n k i col : ℕ) (hi : i < k) (hc : col < n) :
    L+2*(i*n+col)+2≤L+2*k*n := by nlinarith

theorem prefix_entry (original : ℕ→ℝ) (m n k K L B row col : ℕ)
    (s : MachineState) (hr : row < m) (hc : col < n)
    (hK : K+2*m*k≤B) (hL : L+2*k*n≤B)
    (h0 : s.indices 0=k) (h1 : s.indices 1=n)
    (h15 : s.indices 15=K+2*row*k) (h16 : s.indices 16=L+2*col)
    (hm : ∀x, x < B → s.memory x=original x) :
    prefixValue s k=entryValue original n k K L row col := by
  unfold prefixValue entryValue
  apply Finset.sum_congr rfl
  intro i hi
  have hik:=Finset.mem_range.mp hi
  have hleft : readComplex s.memory (s.indices 15) i=
      readComplex original K (row*k+i) := by
    rw [h15,show K+2*row*k=K+2*(row*k) by ring,read_shift]
    exact read_prefix _ _ B _ _ hm (le_trans (left_end K m k row i hr hik) hK)
  have hright : readComplex s.memory (s.indices 16) (s.indices 1*i)=
      readComplex original L (i*n+col) := by
    rw [h16,h1,read_shift,show col+n*i=i*n+col by ring]
    exact read_prefix _ _ B _ _ hm (le_trans (right_end L n k i col hik hc) hL)
  rw [hleft,hright]

theorem flatten_injective (n row col r c : ℕ) (hc : c < n) (hcol : col < n)
    (he : r*n+c=row*n+col) : r=row ∧ c=col := by
  have hn : 0 < n := by omega
  have hmod:=congrArg (fun x=>x%n) he
  have hcc : c=col := by
    simpa [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hcol] using hmod
  constructor
  · exact Nat.eq_of_mul_eq_mul_right hn (by omega)
  · exact hcc

theorem read_before_store (memory original : ℕ→ℝ) (ptr out i : ℕ)
    (h : ∀x, x < out ∨ out+2≤x → memory x=original x)
    (hi : ptr+2*i+2≤out) :
    readComplex memory ptr i=readComplex original ptr i := by
  apply Complex.ext
  · exact h (ptr+2*i) (Or.inl (by omega))
  · exact h (ptr+2*i+1) (Or.inl (by omega))

end NLAGeneralRectangularProductWords
