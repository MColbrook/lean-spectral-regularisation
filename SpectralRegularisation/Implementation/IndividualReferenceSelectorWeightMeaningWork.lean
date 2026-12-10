module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorWeightDataWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorGreedyRootWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorActivationWork

@[expose] public section

/-! The actual stored score, factor, depth, cutoff and power table imply
the exact original paper weight, including all raw signed/zero scores. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorWeightMeaning
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorWeightData NLAIndividualReferenceSelectorPowerMath

theorem ratio_value {initial s : MachineState} {j : ℕ} (h : Cache initial j s)
    (hj : j < initial.indices 0) : NLAIndividualReferenceSelectorGreedyCode.ratioValue s=ratioSq initial j := by
  have hw:=congrArg Complex.re (h.stable.score_words j hj)
  have hr : s.memory (initial.indices 31+2*initial.indices 0+2*j)=score initial j := by
    simpa only [readComplex,Complex.ofReal_re] using hw
  rw [NLAIndividualReferenceSelectorGreedyCode.ratioValue,h.stable.factor,h.stable.score_pointer,h.counter,hr]
  unfold ratioSq
  ring

theorem selected_weight {initial s : MachineState} {j : ℕ} (h : Cache initial j s)
    (hn : 2 ≤ initial.indices 0) (hj : j < initial.indices 0) :
    NLAIndividualReferenceSelectorGreedyRoot.selected s=weight initial j := by
  rw [NLAIndividualReferenceSelectorGreedyRoot.selected,h.stable.cutoff,ratio_value h hj,h.stable.depth]
  by_cases ha : active initial j
  · have hActive:=NLAIndividualReferenceSelectorActivation.active_iff_ratio initial hn j
    rw [if_pos (hActive.mp ha)]
    exact NLAIndividualReferenceSelectorGreedyMath.greedy_weight initial hn j hj ha
  · have hInactive : ¬(256:ℝ)<ratioSq initial j := by
      rw [←NLAIndividualReferenceSelectorActivation.active_iff_ratio initial hn j]
      exact ha
    rw [if_neg hInactive]
    exact (NLAIndividualReferenceSelectorWeightMath.inactive_weight initial j ha).symm

theorem actual_table {initial s : MachineState} (h : Stable initial s) :
    ∀ i,i < s.indices 114181 → s.memory (s.indices 114180+i)=powerValue i := by
  intro i hi
  rw [h.depth] at hi
  rw [h.table]
  exact h.table_words i hi

theorem weight_address {initial s : MachineState} {j : ℕ} (h : Cache initial j s) :
    NLAIndividualReferenceSelectorGreedyCode.weightAddress s=initial.indices 31+4*initial.indices 0+j := by
  simp only [NLAIndividualReferenceSelectorGreedyCode.weightAddress,h.stable.weight_pointer,h.counter]

end NLAIndividualReferenceSelectorWeightMeaning
end
