module

public import SpectralRegularisation.Implementation.RootComplexPairMixTraceWork
public import SpectralRegularisation.Implementation.RootComplexPairMixMemoryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootComplexPairMix
open DeterministicSpectralRegularisation

structure Meta (n a b stride j : ℕ) (s : MachineState) : Prop where
  count : s.indices 0=n
  first : s.indices 15=a
  second : s.indices 16=b
  stride_eq : s.indices 17=stride
  counter : s.indices 48500=j
  one : s.indices 48504=1

structure RegisterFrame (s t : MachineState) : Prop where
  indices : ∀i, (i < 48500 ∨ 48506 ≤ i) → t.indices i=s.indices i
  registers : ∀r, 10 ≤ r → t.registers r=s.registers r

theorem RegisterFrame.trans {s t u : MachineState} (h : RegisterFrame s t)
    (g : RegisterFrame t u) : RegisterFrame s u :=
  ⟨fun i hi => (g.indices i hi).trans (h.indices i hi),
    fun r hr => (g.registers r hr).trans (h.registers r hr)⟩

theorem initialise_meta (s : MachineState) :
    Meta (s.indices 0) (s.indices 15) (s.indices 16) (s.indices 17) 0 (initialisedMix s) := by
  constructor <;> simp [initialisedMix]

theorem initialise_frame (s : MachineState) : RegisterFrame s (initialisedMix s) := by
  constructor
  · intro i hi
    simp [initialisedMix,Function.update_apply,show i ≠ 48500 by omega,show i ≠ 48504 by omega]
  · intro r hr
    rfl

theorem prepare_meta {n a b stride j : ℕ} {s : MachineState} (h : Meta n a b stride j s) :
    Meta n a b stride j (preparedMix s) := by
  rcases h with ⟨h0,h15,h16,h17,hj,h1⟩
  constructor
  · simpa [preparedMix] using h0
  · simpa [preparedMix] using h15
  · simpa [preparedMix] using h16
  · simpa [preparedMix] using h17
  · simpa [preparedMix] using hj
  · simpa [preparedMix] using h1

theorem prepare_frame (s : MachineState) : RegisterFrame s (preparedMix s) := by
  constructor
  · intro i hi
    simp [preparedMix,Function.update_apply,show i ≠ 48501 by omega,show i ≠ 48502 by omega,
      show i ≠ 48503 by omega,show i ≠ 48505 by omega]
  · intro r hr
    simp [preparedMix,Function.update_apply,show r ≠ 0 by omega,show r ≠ 1 by omega,
      show r ≠ 2 by omega,show r ≠ 3 by omega]

theorem calculate_meta {n a b stride j : ℕ} {s : MachineState} (h : Meta n a b stride j s) :
    Meta n a b stride j (calculatedMix s) := by
  rcases calculatedMix_frame s with ⟨hm,hi,hr⟩
  constructor
  · simpa only [hi] using h.count
  · simpa only [hi] using h.first
  · simpa only [hi] using h.second
  · simpa only [hi] using h.stride_eq
  · simpa only [hi] using h.counter
  · simpa only [hi] using h.one

theorem calculate_frame (s : MachineState) : RegisterFrame s (calculatedMix s) := by
  rcases calculatedMix_frame s with ⟨hm,hi,hr⟩
  exact ⟨fun i _ => congrFun hi i,hr⟩

theorem write_meta {n a b stride j : ℕ} {s : MachineState} (h : Meta n a b stride j s) :
    Meta n a b stride j (writtenMix s) := by
  rcases h with ⟨h0,h15,h16,h17,hj,h1⟩
  constructor
  · simpa [writtenMix] using h0
  · simpa [writtenMix] using h15
  · simpa [writtenMix] using h16
  · simpa [writtenMix] using h17
  · simpa [writtenMix] using hj
  · simpa [writtenMix] using h1

theorem write_frame (s : MachineState) : RegisterFrame s (writtenMix s) := by
  constructor
  · intro i hi
    simp [writtenMix,Function.update_apply,show i ≠ 48505 by omega]
  · intro r hr
    rfl

theorem advance_meta {n a b stride j : ℕ} {s : MachineState} (h : Meta n a b stride j s) :
    Meta n a b stride (j+1) (advancedMix s) := by
  rcases h with ⟨h0,h15,h16,h17,hj,h1⟩
  constructor <;> simp [advancedMix,h0,h15,h16,h17,hj,h1]

theorem advance_frame (s : MachineState) : RegisterFrame s (advancedMix s) := by
  constructor
  · intro i hi
    simp [advancedMix,Function.update_apply,show i ≠ 48500 by omega]
  · intro r hr
    rfl

end NLARootComplexPairMix
end
