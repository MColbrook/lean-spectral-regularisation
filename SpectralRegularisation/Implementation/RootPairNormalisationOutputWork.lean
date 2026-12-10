module

public import SpectralRegularisation.Implementation.RootPairNormalisationMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootPairNormalisation
open DeterministicSpectralRegularisation NLARootPositiveSquareBisection

structure Core (initial final : MachineState) : Prop where
  original : ∀ j,j < 4 → final.registers j=initial.registers j
  scale : final.registers 4=pairScale (initial.registers 0) (initial.registers 1) (initial.registers 2) (initial.registers 3)
  scaled0 : final.registers 5=initial.registers 0/final.registers 4
  scaled1 : final.registers 6=initial.registers 1/final.registers 4
  scaled2 : final.registers 7=initial.registers 2/final.registers 4
  scaled3 : final.registers 8=initial.registers 3/final.registers 4
  squareSum : final.registers 9=pairQ (initial.registers 0) (initial.registers 1) (initial.registers 2) (initial.registers 3)
  flag : final.registers 16=if final.registers 4=0 then 0 else 1
  lower : final.registers 15=if pairScale (initial.registers 0) (initial.registers 1) (initial.registers 2) (initial.registers 3)=0 then 0
    else (bounds (pairQ (initial.registers 0) (initial.registers 1) (initial.registers 2) (initial.registers 3)) (initial.indices 0)).1
  upper : final.registers 14=if pairScale (initial.registers 0) (initial.registers 1) (initial.registers 2) (initial.registers 3)=0 then 0
    else (bounds (pairQ (initial.registers 0) (initial.registers 1) (initial.registers 2) (initial.registers 3)) (initial.indices 0)).2
  radius : final.registers 17=pairRadius (initial.registers 0) (initial.registers 1) (initial.registers 2) (initial.registers 3) (initial.indices 0)
  normalised0 : final.registers 10=initial.registers 0/final.registers 17
  normalised1 : final.registers 11=initial.registers 1/final.registers 17
  normalised2 : final.registers 12=initial.registers 2/final.registers 17
  normalised3 : final.registers 13=initial.registers 3/final.registers 17

structure Output (initial final : MachineState) extends Frame initial final, Core initial final : Prop where
  nonnegative : 0 ≤ final.registers 17
  zero_iff : final.registers 17=0 ↔ initial.registers 0=0 ∧ initial.registers 1=0 ∧ initial.registers 2=0 ∧ initial.registers 3=0
  lowerEnergy : (initial.registers 0)^2+(initial.registers 1)^2+
    ((initial.registers 2)^2+(initial.registers 3)^2) ≤ (final.registers 17)^2
  upperEnergy : (final.registers 17)^2 ≤ (1+2*(1/2)^(initial.indices 0))^2*
    ((initial.registers 0)^2+(initial.registers 1)^2+((initial.registers 2)^2+(initial.registers 3)^2))

theorem Core.pc_transfer {s f : MachineState} (h : Core s f) (pc : ℕ) : Core s {f with pc:=pc} := by
  exact ⟨h.original,h.scale,h.scaled0,h.scaled1,h.scaled2,h.scaled3,h.squareSum,h.flag,
    h.lower,h.upper,h.radius,h.normalised0,h.normalised1,h.normalised2,h.normalised3⟩

theorem Core.relocate {s f : MachineState} (h : Core s f) (offset : ℕ) : Core s (relocateState offset f) := by
  exact ⟨h.original,h.scale,h.scaled0,h.scaled1,h.scaled2,h.scaled3,h.squareSum,h.flag,
    h.lower,h.upper,h.radius,h.normalised0,h.normalised1,h.normalised2,h.normalised3⟩

theorem Output.of_core {s f : MachineState} (hFrame : Frame s f) (hCore : Core s f) : Output s f := by
  obtain ⟨hn,hz,hl,hu⟩:=pairRadius_spec (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3) (s.indices 0)
  refine ⟨hFrame,hCore,?_,?_,?_,?_⟩
  · simpa only [hCore.radius] using hn
  · simpa only [hCore.radius] using hz
  · simpa only [hCore.radius] using hl
  · simpa only [hCore.radius] using hu

theorem Core.zero {s t : MachineState} (h : Ready s t) (hc : t.registers 4=0) :
    Core s (zeroFinishState t) := by
  classical
  have hS:=h.scaleArg.trans h.scale
  have h0:=h.componentArg0.trans h.component0
  have h1:=h.componentArg1.trans h.component1
  have h2:=h.componentArg2.trans h.component2
  have h3:=h.componentArg3.trans h.component3
  have hQ:=h.squareSumArg.trans h.squareSum
  have hF : t.registers 16=if pairScale (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3)=0 then 0 else 1 := by
    rw [h.flagArg,h.flag,h.scale]
  have hc0 : pairScale (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3)=0 := hS.symm.trans hc
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    have hj' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases hj' with rfl|rfl|rfl|rfl <;> simp [zeroFinishState,h.original0,h.original1,h.original2,h.original3]
  · simpa [zeroFinishState] using hS
  · simpa [zeroFinishState,hS] using h0
  · simpa [zeroFinishState,hS] using h1
  · simpa [zeroFinishState,hS] using h2
  · simpa [zeroFinishState,hS] using h3
  · simpa [zeroFinishState] using hQ
  · simpa [zeroFinishState,hS] using hF
  · simp [zeroFinishState,hc0]
  · simp [zeroFinishState,hc0]
  · simp [zeroFinishState,pairRadius,hc0]
  · simp [zeroFinishState]
  · simp [zeroFinishState]
  · simp [zeroFinishState]
  · simp [zeroFinishState]

theorem Core.positive {s t : MachineState} (h : CacheWords s t)
    (hc : pairScale (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3) ≠ 0)
    (hLo : t.registers 1=(bounds (pairQ (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3)) (s.indices 0)).1)
    (hHi : t.registers 2=(bounds (pairQ (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3)) (s.indices 0)).2) :
    Core s (positiveFinishState t) := by
  classical
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    have hj' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases hj' with rfl|rfl|rfl|rfl <;>
      simp [positiveFinishState,positiveAState,positiveBState,positiveCState,positiveDState,
        h.original0,h.original1,h.original2,h.original3]
  · simp [positiveFinishState,positiveAState,positiveBState,positiveCState,positiveDState,h.scale]
  · simp [positiveFinishState,positiveAState,positiveBState,positiveCState,positiveDState,h.scale,h.component0]
  · simp [positiveFinishState,positiveAState,positiveBState,positiveCState,positiveDState,h.scale,h.component1]
  · simp [positiveFinishState,positiveAState,positiveBState,positiveCState,positiveDState,h.scale,h.component2]
  · simp [positiveFinishState,positiveAState,positiveBState,positiveCState,positiveDState,h.scale,h.component3]
  · simp [positiveFinishState,positiveAState,positiveBState,positiveCState,positiveDState,h.squareSum]
  · simp [positiveFinishState,positiveAState,positiveBState,positiveCState,positiveDState,h.flag,h.scale]
  · simp [positiveFinishState,positiveAState,positiveBState,positiveCState,positiveDState,hc,hLo]
  · simp [positiveFinishState,positiveAState,positiveBState,positiveCState,positiveDState,hc,hHi]
  · simp [positiveFinishState,positiveAState,positiveBState,positiveCState,positiveDState,pairRadius,hc,h.scale,hHi]
  · simp [positiveFinishState,positiveAState,positiveBState,positiveCState,positiveDState,h.component0,h.scale,hHi,div_div]
  · simp [positiveFinishState,positiveAState,positiveBState,positiveCState,positiveDState,h.component1,h.scale,hHi,div_div]
  · simp [positiveFinishState,positiveAState,positiveBState,positiveCState,positiveDState,h.component2,h.scale,hHi,div_div]
  · simp [positiveFinishState,positiveAState,positiveBState,positiveCState,positiveDState,h.component3,h.scale,hHi,div_div]

end NLARootPairNormalisation
end
