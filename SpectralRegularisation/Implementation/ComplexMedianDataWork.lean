module

public import SpectralRegularisation.Implementation.ComplexMedianProgramWork

@[expose] public section

/-! Derived cached metadata for the fixed median client. These are proof
invariants established by its executed setup, not runtime preconditions. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexMedianData
open DeterministicSpectralRegularisation NLAComplexMedianProgram

structure Cache (n source arena : ℕ) (s : MachineState) : Prop where
  count : s.indices 5100=n
  sourceValue : s.indices 5101=source
  arenaValue : s.indices 5102=arena
  imagBase : s.indices 5103=arena+2*n
  realScratch : s.indices 5104=arena+n
  imagScratch : s.indices 5105=arena+3*n
  zero : s.indices 5109=0
  one : s.indices 5110=1

theorem initialized_cache (s : MachineState) (n source arena : ℕ)
    (hN : s.indices 0=n) (hS : s.indices 15=source) (hA : s.indices 16=arena) :
    Cache n source arena (initialized s) := by
  constructor <;> simp [initialized,hN,hS,hA] <;> omega

theorem initialized_args (s : MachineState) (n source arena : ℕ)
    (hN : s.indices 0=n) (hS : s.indices 15=source) (hA : s.indices 16=arena) :
    (initialized s).indices 0=n ∧ (initialized s).indices 15=source ∧
      (initialized s).indices 16=arena ∧ (initialized s).indices 17=arena+2*n := by
  simp [initialized,hN,hS,hA]
  omega

theorem cache_of_frame (n source arena : ℕ) (s next : MachineState)
    (h : Cache n source arena s) (hFrame : ∀ i, 5017 ≤ i → next.indices i=s.indices i) :
    Cache n source arena next := by
  exact ⟨(hFrame 5100 (by decide)).trans h.count,(hFrame 5101 (by decide)).trans h.sourceValue,
    (hFrame 5102 (by decide)).trans h.arenaValue,(hFrame 5103 (by decide)).trans h.imagBase,
    (hFrame 5104 (by decide)).trans h.realScratch,(hFrame 5105 (by decide)).trans h.imagScratch,
    (hFrame 5109 (by decide)).trans h.zero,(hFrame 5110 (by decide)).trans h.one⟩

theorem beforeHalf_cache (n source arena : ℕ) (s : MachineState) (h : Cache n source arena s) :
    Cache n source arena (beforeHalf s) := by
  constructor
  · simpa [beforeHalf] using h.count
  · simpa [beforeHalf] using h.sourceValue
  · simpa [beforeHalf] using h.arenaValue
  · simpa [beforeHalf] using h.imagBase
  · simpa [beforeHalf] using h.realScratch
  · simpa [beforeHalf] using h.imagScratch
  · simpa [beforeHalf] using h.zero
  · simpa [beforeHalf] using h.one

theorem beforeRealSort_cache (n source arena : ℕ) (s : MachineState) (h : Cache n source arena s) :
    Cache n source arena (beforeRealSort s) := by
  constructor
  · simpa [beforeRealSort] using h.count
  · simpa [beforeRealSort] using h.sourceValue
  · simpa [beforeRealSort] using h.arenaValue
  · simpa [beforeRealSort] using h.imagBase
  · simpa [beforeRealSort] using h.realScratch
  · simpa [beforeRealSort] using h.imagScratch
  · simpa [beforeRealSort] using h.zero
  · simpa [beforeRealSort] using h.one

theorem beforeRealSort_args (n source arena : ℕ) (s : MachineState)
    (h : Cache n source arena s) (hMiddle : s.indices 1=n/2) :
    (beforeRealSort s).indices 0=n ∧ (beforeRealSort s).indices 15=arena ∧
      (beforeRealSort s).indices 16=arena+n ∧ (beforeRealSort s).indices 5106=n/2 := by
  simp [beforeRealSort,h.zero,h.count,h.arenaValue,h.realScratch,hMiddle]

theorem beforeImagSort_cache (n source arena : ℕ) (s : MachineState) (h : Cache n source arena s) :
    Cache n source arena (beforeImagSort s) := by
  constructor
  · simpa [beforeImagSort] using h.count
  · simpa [beforeImagSort] using h.sourceValue
  · simpa [beforeImagSort] using h.arenaValue
  · simpa [beforeImagSort] using h.imagBase
  · simpa [beforeImagSort] using h.realScratch
  · simpa [beforeImagSort] using h.imagScratch
  · simpa [beforeImagSort] using h.zero
  · simpa [beforeImagSort] using h.one

theorem beforeImagSort_args (n source arena : ℕ) (s : MachineState) (h : Cache n source arena s) :
    (beforeImagSort s).indices 0=n ∧ (beforeImagSort s).indices 15=arena+2*n ∧
      (beforeImagSort s).indices 16=arena+3*n ∧
      (beforeImagSort s).indices 5106=s.indices 5106 ∧
      (beforeImagSort s).indices 5107=s.indices 5002 := by
  simp [beforeImagSort,h.zero,h.count,h.imagBase,h.imagScratch]

theorem finished_args (n source arena : ℕ) (s : MachineState) (h : Cache n source arena s) :
    (finished s).indices 0=n ∧ (finished s).indices 15=source ∧ (finished s).indices 16=arena := by
  simp [finished,h.zero,h.count,h.sourceValue,h.arenaValue]

end NLAComplexMedianData
end
