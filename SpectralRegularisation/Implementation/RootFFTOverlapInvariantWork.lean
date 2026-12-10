module

public import SpectralRegularisation.Implementation.RootFFTOverlapBodyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootFFTOverlapDecoder
open DeterministicSpectralRegularisation NLAToomWeightedAccumulate NLAToomShiftedAccumulate

theorem source_coefficient_index_lt (L b q i : ℕ) (hL : 0 < L)
    (hq : q < L) (hi : i < 2*b) :
    reverseIndex L q*(2*b)+i < 2*L*b := by
  have hr:=reverseIndex_lt L q hL hq
  have hm:=Nat.mul_le_mul_right (2*b) (show reverseIndex L q+1 ≤ L by omega)
  nlinarith

theorem BodyOutput.outside_word {L b source output q : ℕ} {s f : MachineState}
    (h : BodyOutput L b source output q s f) (j : ℕ)
    (hj : j < q*b ∨ q*b+2*b ≤ j) :
    complexWord f.memory output j=complexWord s.memory output j := by
  have hs : output+q*(2*b)=output+2*(q*b) := by ring
  have he : output+2*(q*b)+4*b=output+2*(q*b+2*b) := by ring
  have hm:=h.memoryFrame
  rw [hs,he] at hm
  apply Complex.ext
  · exact hm (output+2*j) (by omega)
  · exact hm (output+2*j+1) (by omega)

theorem body_valid {L b source output q : ℕ} {initial s f : MachineState}
    (h : Valid L b source output initial q s) (hq : q < L-1)
    (ho : BodyOutput L b source output q s f) (hp : f.pc=0) :
    Valid L b source output initial (q+1) f := by
  constructor
  · exact ho.cache
  · exact hp
  · omega
  · intro j hj
    rw [partialValue_succ]
    by_cases hwithin : q*b ≤ j ∧ j-q*b < 2*b
    · rw [if_pos hwithin]
      have hw:=ho.values (j-q*b) hwithin.2
      have hpout : output+q*(2*b)=output+2*(q*b) := by ring
      have hpsrc : source+reverseIndex L q*(4*b)=
          source+2*(reverseIndex L q*(2*b)) := by ring
      rw [hpout,hpsrc,complexWord_shift,complexWord_shift,complexWord_shift,
        show q*b+(j-q*b)=j by omega] at hw
      have hidx:=source_coefficient_index_lt L b q (j-q*b) h.cache.inputs.positive
        (by omega) hwithin.2
      have hs:=source_word_kept L b source output initial.memory s.memory
        h.cache.inputs.separation h.memoryFrame _ hidx
      rw [h.values j hj,hs] at hw
      exact hw
    · rw [if_neg hwithin,add_zero,
        ho.outside_word j (by omega),h.values j hj]
  · intro x hx
    have hend:=output_block_end L b output q hq
    have hlocal : x < output+q*(2*b) ∨ output+q*(2*b)+4*b ≤ x := by
      rcases hx with hbefore|hafter
      · left
        omega
      · right
        omega
    exact (ho.memoryFrame x hlocal).trans (h.memoryFrame x hx)
  · intro i hi
    exact (ho.indexFrame i hi).trans (h.indexFrame i hi)
  · intro r hr
    exact (ho.realFrame r hr).trans (h.realFrame r hr)

end NLARootFFTOverlapDecoder
end
