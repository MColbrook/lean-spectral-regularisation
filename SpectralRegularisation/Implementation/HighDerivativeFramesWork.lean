module

/- Concrete derivative arguments, immutable metadata and physical word frames.
   These are derived helper lemmas, not additional endpoint input promises. -/
public import SpectralRegularisation.Implementation.HighDerivativeSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
namespace NLAHighDerivativeFrames
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
  NLAHighDerivativeProgram NLAHighDerivativeSetup

theorem cache_arguments (N source arena : ℕ) (s : MachineState)
    (hN : s.indices 0=N) (hSource : s.indices 15=source) (hArena : s.indices 17=arena) :
    (cacheReady s).indices 0=N ∧ (cacheReady s).indices 15=source ∧
      (cacheReady s).indices 16=arena ∧ (cacheReady s).indices 17=arena+2*N := by
  simp [cacheReady,returned,cacheResult,NLAHighDerivativeSetup.zeroState,relocateState,cacheAssignments,
    run,applyAssignment,destination,value,hN,hSource,hArena,Nat.mul_comm]

theorem cache_center (s : MachineState) :
    NLATaylorScalingMachine.center (cacheReady s)=NLATaylorScalingMachine.center s := by
  apply Complex.ext
  · exact cache_high_registers s 10 (by decide)
  · exact cache_high_registers s 11 (by decide)

theorem Caches.prepared (N l source arena b : ℕ) (assignments : List Assignment)
    (s : MachineState) (h : Caches N l source arena s)
    (hBound : ∀ a∈assignments, destination a<4300) :
    Caches N l source arena (prepared b assignments s) :=
  h.transfer N l source arena (prepared_high b assignments s hBound)

theorem descale_destinations : ∀ a∈descaleAssignments, destination a<4300 := by decide
theorem normalization_destinations : ∀ a∈normalizationAssignments, destination a<4300 := by decide
theorem return_destinations : ∀ a∈returnAssignments, destination a<4300 := by decide

theorem low_coefficients (N source boundary : ℕ) (before after : ℕ → ℝ)
    (hSeparate : source+2*N ≤ boundary) (hFrame : ∀ x, x<boundary → after x=before x) :
    ∀ i < N, readComplex after source i=readComplex before source i := by
  intro i hi
  apply Complex.ext
  · exact hFrame _ (by omega)
  · exact hFrame _ (by omega)

theorem frame_of_subinterval (before after : ℕ → ℝ) (lower upper start finish : ℕ)
    (hStart : lower ≤ start) (hFinish : finish ≤ upper)
    (hFrame : ∀ x, x<start ∨ finish ≤ x → after x=before x) :
    ∀ x, x<lower ∨ upper ≤ x → after x=before x := by
  intro x hx
  apply hFrame
  rcases hx with hx|hx
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

end NLAHighDerivativeFrames
end
