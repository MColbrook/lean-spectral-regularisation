module

public import SpectralRegularisation.Implementation.SourceAuxiliaryTablesRootWork
public import SpectralRegularisation.Implementation.SourceStructuredGramAlgebraWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceAuxiliaryNodeValues
open NLASourceStructuredGramAlgebra NLAStructuredNodeExtensionValues

def auxiliary (n : ℕ) (offset : ℝ) (i : Fin n) : ℝ := offset+(i.val:ℝ)/(n:ℝ)

theorem fraction_range (n : ℕ) (i : Fin n) :
    0 ≤ (i.val:ℝ)/(n:ℝ) ∧ (i.val:ℝ)/(n:ℝ)<1 := by
  have hn : (0:ℝ)<n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hi : (i.val:ℝ)<n := by exact_mod_cast i.isLt
  exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,(div_lt_one hn).mpr hi⟩

theorem auxiliary_injective (n : ℕ) (offset : ℝ) : Function.Injective (auxiliary n offset) := by
  intro i j h
  have hn : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_zero_of_lt i.isLt)
  change offset+(i.val:ℝ)/(n:ℝ)=offset+(j.val:ℝ)/(n:ℝ) at h
  have hDiv : (i.val:ℝ)/(n:ℝ)=(j.val:ℝ)/(n:ℝ) := by linarith
  field_simp [hn] at hDiv
  exact Fin.ext (by exact_mod_cast hDiv)

theorem complex_auxiliary_injective (n : ℕ) (offset : ℝ) :
    Function.Injective (realNodes (auxiliary n offset)) := by
  intro i j h
  apply auxiliary_injective n offset
  exact Complex.ofReal_injective h

theorem auxiliary_norm_bound (n : ℕ) (offset : ℝ) (hLower : 0 ≤ offset) (hUpper : offset ≤ 12) (i : Fin n) :
    ‖realNodes (auxiliary n offset) i‖ ≤ 16 := by
  obtain ⟨hFrac,hFracUpper⟩ := fraction_range n i
  have hPos : 0 ≤ auxiliary n offset i := by dsimp [auxiliary];linarith
  have hBound : auxiliary n offset i ≤ 16 := by dsimp [auxiliary];linarith
  simpa only [realNodes,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hPos] using hBound

theorem auxiliary_lists_apart (n : ℕ) (i j : Fin n) :
    realNodes (auxiliary n 8) i≠realNodes (auxiliary n 12) j := by
  intro h
  have he := congrArg Complex.re h
  change 8+(i.val:ℝ)/(n:ℝ)=12+(j.val:ℝ)/(n:ℝ) at he
  have hi := fraction_range n i
  have hj := fraction_range n j
  linarith

theorem nodes_of_words (n destination : ℕ) (offset : ℝ) (memory : ℕ → ℝ)
    (hWords : ∀ j<n, memory (destination+2*j)=offset+(j:ℝ)/(n:ℝ) ∧ memory (destination+2*j+1)=0) :
    nodeList memory destination n=realNodes (auxiliary n offset) := by
  funext i
  apply Complex.ext
  · exact (hWords i.val i.isLt).1
  · exact (hWords i.val i.isLt).2

end NLASourceAuxiliaryNodeValues
