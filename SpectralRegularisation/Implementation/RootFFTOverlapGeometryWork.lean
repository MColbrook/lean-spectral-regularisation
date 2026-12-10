module

public import SpectralRegularisation.Implementation.RootFFTOverlapProgramWork
public import SpectralRegularisation.Implementation.ToomShiftedAccumulateWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootFFTOverlapDecoder
open NLAToomWeightedAccumulate

theorem reverseIndex_lt (L q : ℕ) (hL : 0 < L) (hq : q < L) :
    reverseIndex L q < L := by
  by_cases hz : q=0 <;> simp [reverseIndex,hz] <;> omega

theorem source_block_end (L b source q : ℕ) (hL : 0 < L) (hq : q < L) :
    source+reverseIndex L q*(4*b)+4*b ≤ source+4*L*b := by
  have hr:=reverseIndex_lt L q hL hq
  have hm:=Nat.mul_le_mul_right (4*b) (show reverseIndex L q+1 ≤ L by omega)
  nlinarith

theorem output_block_end (L b output q : ℕ) (hq : q < L-1) :
    output+q*(2*b)+4*b ≤ output+2*L*b := by
  have hm:=Nat.mul_le_mul_right (2*b) (show q+2 ≤ L by omega)
  nlinarith

theorem block_separation (L b source output q : ℕ) (hL : 0 < L) (hq : q < L-1)
    (hsep : source+4*L*b ≤ output ∨ output+2*L*b ≤ source) :
    (output+q*(2*b))+2*(2*b) ≤ source+reverseIndex L q*(4*b) ∨
    (source+reverseIndex L q*(4*b))+2*(2*b) ≤ output+q*(2*b) := by
  have hs:=source_block_end L b source q hL (by omega)
  have ho:=output_block_end L b output q hq
  rcases hsep with h|h
  · right
    nlinarith
  · left
    nlinarith

theorem source_word_kept (L b source output : ℕ) (before after : ℕ→ℝ)
    (hsep : source+4*L*b ≤ output ∨ output+2*L*b ≤ source)
    (hframe : ∀x,x < output ∨ output+2*L*b ≤ x → after x=before x)
    (i : ℕ) (hi : i < 2*L*b) :
    complexWord after source i=complexWord before source i := by
  simp only [Nat.mul_assoc] at hsep hi hframe
  have hr:=hframe (source+2*i) (by rcases hsep with h|h <;> omega)
  have him:=hframe (source+2*i+1) (by rcases hsep with h|h <;> omega)
  exact Complex.ext hr him

theorem partialValue_succ (L b source : ℕ) (memory : ℕ→ℝ) (q j : ℕ) :
    partialValue L b source memory (q+1) j=
      partialValue L b source memory q j+
        (if q*b ≤ j ∧ j-q*b < 2*b then
          (L:ℂ)⁻¹*complexWord memory source (reverseIndex L q*(2*b)+(j-q*b)) else 0) := by
  simp only [partialValue,Finset.sum_range_succ]

theorem partialValue_zero (L b source j : ℕ) (memory : ℕ→ℝ) :
    partialValue L b source memory 0 j=0 := by
  simp [partialValue]

end NLARootFFTOverlapDecoder
end
