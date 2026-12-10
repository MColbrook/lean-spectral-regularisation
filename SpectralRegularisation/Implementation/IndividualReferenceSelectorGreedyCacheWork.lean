module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorGreedyCodeWork

@[expose] public section

/-! Exact descending-loop metadata, full source memory, and power-table
meaning. The table premise is discharged by the executed power producer. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorGreedyCache
open DeterministicSpectralRegularisation NLAIndividualReferenceSelectorGreedyCode
  NLAIndividualReferenceSelectorPowerMath

theorem prepared_cache (initial : MachineState) :
    Cache initial (initial.indices 114181) 0 1 (prepared initial) := by
  constructor
  · simp [prepared]
  · simp [prepared]
  · simp [prepared]
  · simp [prepared]
  · simp [prepared]
  · simp [prepared]
  · simp [prepared]
  · rfl
  · intro i hi
    rcases hi with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    simp [prepared,h1,h2,h3,h4,h5,h6,h7,h8]
  · intro i hi
    rcases hi with ⟨h1,h2,h3,h4,h5⟩
    simp [prepared,h1,h2,h3,h4,h5]

theorem descended_cache {initial s : MachineState} {j g : ℕ} {p : ℝ}
    (h : Cache initial j g p s) : Cache initial (j-1) (nextGamma s) (nextPower s) (descended s) := by
  constructor
  · simp [descended,h.level]
  · simp [descended]
  · simp [descended]
  · simpa only [descended,Function.update_apply,show (18:ℕ)≠19 by decide,
      show (18:ℕ)≠22 by decide,show (18:ℕ)≠20 by decide,if_false] using h.ratio
  · simpa [descended] using h.one
  · simpa [descended] using h.two
  · simpa [descended] using h.zero
  · exact h.memory
  · intro i hi
    have h1 : i≠114201:=hi.1
    have h2 : i≠114202:=hi.2.1
    have h3 : i≠114204:=hi.2.2.1
    simpa only [descended,Function.update_apply,h1,h2,h3,if_false] using h.metadata i hi
  · intro i hi
    have h1 : i≠19:=hi.2.1
    have h2 : i≠20:=hi.2.2.1
    have h3 : i≠22:=hi.2.2.2.1
    simpa only [descended,Function.update_apply,h1,h2,h3,if_false] using h.reals i hi

theorem trial_value {initial s : MachineState} {j g : ℕ} {p : ℝ}
    (h : Cache initial (j+1) g p s)
    (hTable : initial.memory (initial.indices 114180+j)=powerValue j) :
    trialValue s=powerValue j := by
  have hBase:=h.metadata 114180 (by unfold ProtectedIndex;decide)
  simp only [trialValue,h.memory,hBase,h.level,Nat.add_sub_cancel]
  exact hTable

theorem next_gamma {initial s : MachineState} {j g : ℕ} {p : ℝ}
    (h : Cache initial (j+1) g p s)
    (hTable : initial.memory (initial.indices 114180+j)=powerValue j) :
    nextGamma s=2*g+(if p*powerValue j ≤ ratioValue initial then 1 else 0) := by
  simp only [nextGamma,candidateValue,h.gamma,h.power,h.ratio,trial_value h hTable]

theorem next_power {initial s : MachineState} {j g : ℕ} {p : ℝ}
    (h : Cache initial (j+1) g p s)
    (hTable : initial.memory (initial.indices 114180+j)=powerValue j) :
    nextPower s=if p*powerValue j ≤ ratioValue initial then p*powerValue j else p := by
  simp only [nextPower,candidateValue,h.power,h.ratio,trial_value h hTable]

end NLAIndividualReferenceSelectorGreedyCache
end
