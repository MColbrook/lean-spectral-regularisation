module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPointCacheWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPointAuxWork

@[expose] public section

/-! Ordinary counter/minimum changes preserve the exact scan invariant.
The current distance word is supplied only to this internal lemma after
its actual ten-step execution; it is not a raw-selector premise. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorPointCacheSteps
open DeterministicSpectralRegularisation NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorGapMath NLAIndividualReferenceSelectorPointCache
  NLAIndividualReferenceSelectorPointAux

theorem cache_after_skip {initial s : MachineState} {j : ℕ} (h : Cache initial j s)
    (hEqual : j=initial.indices 114106) : Cache initial (j+1) (advanced s) := by
  constructor
  · intro i hi
    have hne : i≠114110 := by unfold StableIndex at hi;omega
    simpa only [advanced,Function.update_apply,hne,if_false] using h.metadata i hi
  · simpa only [advanced,Function.update_apply,show (114131:ℕ)≠114110 by decide,if_false] using h.one
  · simpa only [advanced,Function.update_apply,show (114132:ℕ)≠114110 by decide,if_false] using h.two
  · simp [advanced,h.counter]
  · exact h.real_center
  · exact h.imaginary_center
  · change s.registers 8=_
    rw [scan,if_pos hEqual]
    exact h.minimum
  · exact h.memory
  · exact h.reals

theorem cache_after_minimum {initial s : MachineState} {j : ℕ} (h : Cache initial j s)
    (hDifferent : j≠initial.indices 114106)
    (hValue : s.registers 9=distanceSq initial.memory (initial.indices 114101) (initial.indices 114106) j) :
    Cache initial (j+1) (advanced (minimized s)) := by
  constructor
  · intro i hi
    have hne : i≠114110 := by unfold StableIndex at hi;omega
    simpa only [advanced,minimized,Function.update_apply,hne,if_false] using h.metadata i hi
  · simpa only [advanced,minimized,Function.update_apply,show (114131:ℕ)≠114110 by decide,if_false] using h.one
  · simpa only [advanced,minimized,Function.update_apply,show (114132:ℕ)≠114110 by decide,if_false] using h.two
  · simp [advanced,minimized,h.counter]
  · simpa only [advanced,minimized,Function.update_apply,show (0:ℕ)≠8 by decide,if_false] using h.real_center
  · simpa only [advanced,minimized,Function.update_apply,show (1:ℕ)≠8 by decide,if_false] using h.imaginary_center
  · simp [advanced,minimized,scan,hDifferent,h.minimum,hValue]
  · exact h.memory
  · intro i hi
    have hne : i≠8 := by omega
    simpa only [advanced,minimized,Function.update_apply,hne,if_false] using h.reals i hi

end NLAIndividualReferenceSelectorPointCacheSteps
end
