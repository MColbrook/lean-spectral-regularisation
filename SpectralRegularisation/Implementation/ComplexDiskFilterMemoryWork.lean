module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

/-! AI ordinary interleaved complex-word output and exact two-store frames. -/
noncomputable section
namespace NLAComplexDiskFilterMemory

def Words (memory : ℕ → ℝ) (base : ℕ) (xs : List ℂ) : Prop :=
  ∀ i z, xs[i]?=some z → memory (base+2*i)=z.re ∧ memory (base+2*i+1)=z.im

def writePair (memory : ℕ → ℝ) (address : ℕ) (z : ℂ) : ℕ → ℝ :=
  Function.update (Function.update memory address z.re) (address+1) z.im

theorem writePair_re (memory : ℕ → ℝ) (address : ℕ) (z : ℂ) :
    writePair memory address z address=z.re := by simp [writePair]

theorem writePair_im (memory : ℕ → ℝ) (address : ℕ) (z : ℂ) :
    writePair memory address z (address+1)=z.im := by simp [writePair]

theorem writePair_outside (memory : ℕ → ℝ) (address a : ℕ) (z : ℂ)
    (ha : a≠address) (ha' : a≠address+1) : writePair memory address z a=memory a := by
  simp [writePair,Function.update_of_ne ha,Function.update_of_ne ha']

theorem words_writePair_append (memory : ℕ → ℝ) (base : ℕ) (xs : List ℂ)
    (h : Words memory base xs) (z : ℂ) :
    Words (writePair memory (base+2*xs.length) z) base (xs++[z]) := by
  intro i v hv
  by_cases hi : i<xs.length
  · have hread : xs[i]?=some v := by simpa [List.getElem?_append,hi] using hv
    have hm:=h i v hread
    constructor
    · rw [writePair_outside _ _ _ _ (by omega) (by omega)]; exact hm.1
    · rw [writePair_outside _ _ _ _ (by omega) (by omega)]; exact hm.2
  · have hb := (List.getElem?_eq_some_iff.mp hv).1
    have he : i=xs.length := by simp only [List.length_append,List.length_singleton] at hb; omega
    subst i
    have hvz : z=v := by simpa [List.getElem?_append] using hv
    subst v
    exact ⟨writePair_re _ _ _,writePair_im _ _ _⟩

theorem outside_writePair_append (original memory : ℕ → ℝ) (base K : ℕ) (z : ℂ)
    (h : ∀ a, a∉Set.Ico base (base+2*K) → memory a=original a) :
    ∀ a, a∉Set.Ico base (base+2*(K+1)) →
      writePair memory (base+2*K) z a=original a := by
  intro a ha
  have h0 : a≠base+2*K := by simp only [Set.mem_Ico,not_and_or,not_le,not_lt] at ha; omega
  have h1 : a≠base+2*K+1 := by simp only [Set.mem_Ico,not_and_or,not_le,not_lt] at ha; omega
  rw [writePair_outside _ _ _ _ h0 h1]
  apply h a
  simp only [Set.mem_Ico,not_and_or,not_le,not_lt] at ha ⊢
  omega

end NLAComplexDiskFilterMemory
end
