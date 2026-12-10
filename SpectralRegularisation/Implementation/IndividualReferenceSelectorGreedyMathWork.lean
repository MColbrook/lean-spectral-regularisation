module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorWeightMathWork

@[expose] public section

/-! Exact descending binary weights. The ordinary program can update its
natural accumulator by gamma:=2*gamma+bit while scanning the REAL squaring
table backwards; no natural division or real-to-index instruction is used. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorGreedyMath
open DeterministicSpectralRegularisation NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorWeightMath
open scoped Classical

def greedy (a : ℝ) : ℕ → ℕ → ℝ → ℕ
  | 0,g,_p => g
  | j+1,g,p => if p*(4:ℝ)^(2^j) ≤ a then
      greedy a j (2*g+1) (p*(4:ℝ)^(2^j)) else greedy a j (2*g) p

theorem greedy_correct (a : ℝ) (j g : ℕ) (p : ℝ)
    (hp : p=(4:ℝ)^(g*2^j)) (hLower : p ≤ a) (hUpper : a<p*(4:ℝ)^(2^j)) :
    (4:ℝ)^(greedy a j g p) ≤ a ∧ a<(4:ℝ)^(greedy a j g p+1) := by
  induction j generalizing g p with
  | zero =>
    simp only [pow_zero,mul_one] at hp
    simpa only [greedy,hp,pow_zero,pow_one,pow_succ] using And.intro hLower hUpper
  | succ j ih =>
    have hPower : (4:ℝ)^(2^(j+1))=((4:ℝ)^(2^j))^2 := by
      rw [Nat.pow_succ,pow_mul]
    by_cases h : p*(4:ℝ)^(2^j) ≤ a
    · have hNext : p*(4:ℝ)^(2^j)=(4:ℝ)^((2*g+1)*2^j) := by
        rw [hp,←pow_add]
        congr 1
        rw [Nat.pow_succ]
        ring
      have hu : a<(p*(4:ℝ)^(2^j))*(4:ℝ)^(2^j) := by
        rw [hPower] at hUpper
        convert hUpper using 1 <;> ring
      simpa only [greedy,if_pos h] using ih (2*g+1) (p*(4:ℝ)^(2^j)) hNext h hu
    · have hNext : p=(4:ℝ)^((2*g)*2^j) := by
        rw [hp]
        congr 1
        rw [Nat.pow_succ]
        ring
      simpa only [greedy,if_neg h] using ih (2*g) p hNext hLower (lt_of_not_ge h)

theorem greedy_from_depth (initial : MachineState) (i : ℕ)
    (hi : i < initial.indices 0) (hOne : 1 ≤ ratioSq initial i) :
    (4:ℝ)^(greedy (ratioSq initial i) (depth initial) 0 1) ≤ ratioSq initial i ∧
      ratioSq initial i<(4:ℝ)^(greedy (ratioSq initial i) (depth initial) 0 1+1) := by
  apply greedy_correct
  · simp
  · exact hOne
  · simpa only [one_mul] using (ratio_le_maxRatio initial i hi).trans_lt (depth_upper initial)

theorem greedy_weight (initial : MachineState) (hn : 2 ≤ initial.indices 0)
    (i : ℕ) (hi : i < initial.indices 0) (ha : active initial i) :
    greedy (ratioSq initial i) (depth initial) 0 1=weight initial i := by
  have hOne : 1 ≤ ratioSq initial i := by linarith only [active_ratio initial hn i ha]
  have h:=greedy_from_depth initial i hi hOne
  exact (weight_unique initial hn i _ hi ha h.1 h.2).symm

end NLAIndividualReferenceSelectorGreedyMath
end
