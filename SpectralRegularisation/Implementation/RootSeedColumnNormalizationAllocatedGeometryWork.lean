module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationAllocatedTransposeWork
public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationLoopWork

@[expose] public section

/-! Arena and charged-clock arithmetic, kept independent of concrete
execution terms so imported instruction lists stay opaque. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationAllocatedGeometry
open DeterministicSpectralRegularisation
  NLARootSeedColumnNormalizationAllocatedState

theorem raw_frame (n front : ℕ) (initial final : MachineState)
    (h : NLARootSeedColumnNormalizationLoop.Result n front (front+2*(n*n))
      (front+4*(n*n)) (front+8*(n*n)) initial final) :
    Frame front (front+8*(n*n)+2*n) initial final := by
  refine ⟨?_,?_,h.reals⟩
  · intro a ha
    apply h.memory a
    all_goals try simp only [Nat.mul_assoc]
    all_goals omega
  · intro i hi
    exact h.indices i (by unfold StableIndex at hi;omega) (by unfold StableIndex at hi;omega)

theorem clock_bound (n ticks : ℕ)
    (ht : ticks ≤ 4*NLAOrdinaryRectangularTransposeProgram.transposeClock n n+300*(n+1)^2+94) :
    ticks ≤ 1000*(n+1)^2 := by
  dsimp only [NLAOrdinaryRectangularTransposeProgram.transposeClock] at ht
  nlinarith

end NLARootSeedColumnNormalizationAllocatedGeometry
end
