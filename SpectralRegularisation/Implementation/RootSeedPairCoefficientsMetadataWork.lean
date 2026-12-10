module

public import SpectralRegularisation.Implementation.RootSeedPairCoefficientsWriterWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedPairCoefficients
open DeterministicSpectralRegularisation

theorem core_low_transfer {s u f : MachineState}
    (h : NLARootPairNormalisation.Core s u)
    (hLow : ∀r, r < 18 → f.registers r=u.registers r) :
    NLARootPairNormalisation.Core s f := by
  rcases h with ⟨h0,h4,h5,h6,h7,h8,h9,h16,h15,h14,h17,h10,h11,h12,h13⟩
  have e4:=hLow 4 (by decide)
  have e17:=hLow 17 (by decide)
  constructor
  · intro j hj
    rw [hLow j (by omega)]
    exact h0 j hj
  · simpa only [hLow 4 (by decide)] using h4
  · simpa only [hLow 5 (by decide),e4] using h5
  · simpa only [hLow 6 (by decide),e4] using h6
  · simpa only [hLow 7 (by decide),e4] using h7
  · simpa only [hLow 8 (by decide),e4] using h8
  · simpa only [hLow 9 (by decide)] using h9
  · simpa only [hLow 16 (by decide),e4] using h16
  · simpa only [hLow 15 (by decide)] using h15
  · simpa only [hLow 14 (by decide)] using h14
  · simpa only [e17] using h17
  · simpa only [hLow 10 (by decide),e17] using h10
  · simpa only [hLow 11 (by decide),e17] using h11
  · simpa only [hLow 12 (by decide),e17] using h12
  · simpa only [hLow 13 (by decide),e17] using h13

structure Output (s f : MachineState) extends NLARootPairNormalisation.Core s f : Prop where
  memory : f.memory=s.memory
  indices : ∀i, (i=0 ∨ 3 ≤ i) → f.indices i=s.indices i
  reals : ∀r, 79 ≤ r → f.registers r=s.registers r
  nonnegative : 0 ≤ f.registers 17
  zero_iff : f.registers 17=0 ↔ s.registers 0=0 ∧ s.registers 1=0 ∧ s.registers 2=0 ∧ s.registers 3=0
  lowerEnergy : (s.registers 0)^2+(s.registers 1)^2+((s.registers 2)^2+(s.registers 3)^2)≤(f.registers 17)^2
  upperEnergy : (f.registers 17)^2≤(1+2*(1/2)^(s.indices 0))^2*((s.registers 0)^2+(s.registers 1)^2+((s.registers 2)^2+(s.registers 3)^2))
  left : coefficients f.registers 60=if f.registers 16=0 then 1 else leftValues f.registers
  right : coefficients f.registers 68=if f.registers 16=0 then 1 else rightValues f.registers

end NLARootSeedPairCoefficients
end
