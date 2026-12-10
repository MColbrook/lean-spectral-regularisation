module

public import SpectralRegularisation.Implementation.RootSeedCoefficientUpperPhaseWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientUpperMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

theorem Data.transfer {initial s f : MachineState} (h : Data initial s)
    (hc : Cache initial f) (hm : f.memory=s.memory)
    (hi : ∀ i, 66400 ≤ i → f.indices i=s.indices i)
    (hr : ∀ r, 10 ≤ r → f.registers r=s.registers r) : Data initial f := by
  constructor
  · exact hc
  · simpa only [hm] using h.reverse_values
  · simpa only [hm] using h.upper_values
  · intro addr ha
    exact (congrFun hm addr).trans (h.outside addr ha)
  · intro i hiBound
    exact (hi i hiBound).trans (h.indices i hiBound)
  · intro i hiBound
    exact (hr i hiBound).trans (h.reals i hiBound)

structure Output (initial f : MachineState) : Prop where
  count : f.indices 0=initial.indices 0
  source : f.indices 15=initial.indices 15
  reverse : f.indices 16=initial.indices 16
  target : f.indices 17=initial.indices 17
  data : Data initial f

theorem coefficientUpper_clock_bound (n tu : ℕ) (ht : tu ≤ 100*(n+1)^2) :
    7+1+(11*(n+1)+7)+1+3+1+tu+1+4+1 ≤ 150*(n+1)^2 := by
  nlinarith

end NLARootSeedCoefficientUpperMachine
end
