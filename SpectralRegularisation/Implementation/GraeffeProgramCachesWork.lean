module

public import SpectralRegularisation.Implementation.GraeffeProgramControlWork

@[expose] public section

noncomputable section
namespace NLAGraeffeProgramCaches
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAGraeffeProgramControl

structure Caches (count source arena : ℕ) (s : MachineState) : Prop where
  count_eq : s.indices 3100 = count
  source_eq : s.indices 3101 = source
  arena_eq : s.indices 3102 = arena
  convolution_eq : s.indices 3103 = arena+2*count
  zero : s.indices 3104 = 0
  twice_eq : s.indices 3106 = 2*count

theorem Caches.prefix (count source arena : ℕ) (s : MachineState)
    (hCount : s.indices 0 = count) (hSource : s.indices 15 = source) (hArena : s.indices 17 = arena) :
    Caches count source arena (prefixState s) := by
  constructor <;> simp [prefixState,hCount,hSource,hArena,Nat.mul_comm]

theorem Caches.transfer {count source arena : ℕ} {s t : MachineState}
    (h : Caches count source arena s) (hi : ∀ r, 3100 ≤ r → t.indices r = s.indices r) :
    Caches count source arena t := by
  constructor
  · rw [hi 3100 (by decide)];exact h.count_eq
  · rw [hi 3101 (by decide)];exact h.source_eq
  · rw [hi 3102 (by decide)];exact h.arena_eq
  · rw [hi 3103 (by decide)];exact h.convolution_eq
  · rw [hi 3104 (by decide)];exact h.zero
  · rw [hi 3106 (by decide)];exact h.twice_eq

theorem Caches.productReady {count source arena : ℕ} {s : MachineState}
    (h : Caches count source arena s) : Caches count source arena (productReady s) := by
  constructor <;> simp [NLAGraeffeProgramControl.productReady,h.count_eq,h.source_eq,h.arena_eq,h.convolution_eq,h.zero,h.twice_eq]

theorem Caches.contractionReady {count source arena : ℕ} {s : MachineState}
    (h : Caches count source arena s) (code : Program) : Caches count source arena (contractionReady code s) := by
  constructor <;> simp [NLAGraeffeProgramControl.contractionReady,h.count_eq,h.source_eq,h.arena_eq,h.convolution_eq,h.zero,h.twice_eq]

theorem Caches.restored {count source arena : ℕ} {s : MachineState}
    (h : Caches count source arena s) (code : Program) : Caches count source arena (restored code s) := by
  constructor <;> simp [NLAGraeffeProgramControl.restored,h.count_eq,h.source_eq,h.arena_eq,h.convolution_eq,h.zero,h.twice_eq]

theorem productReady_arguments {count source arena : ℕ} {s : MachineState}
    (h : Caches count source arena s) :
    (productReady s).indices 0 = count ∧ (productReady s).indices 1 = count ∧
      (productReady s).indices 15 = source ∧ (productReady s).indices 16 = arena ∧
      (productReady s).indices 17 = arena+2*count ∧ (productReady s).indices 18 = arena+2*count+4*count := by
  simp [productReady,h.count_eq,h.source_eq,h.arena_eq,h.convolution_eq,h.twice_eq]
  omega

theorem contractionReady_arguments {count source arena : ℕ} {s : MachineState}
    (h : Caches count source arena s) (code : Program) :
    (contractionReady code s).indices 0 = count ∧
      (contractionReady code s).indices 15 = arena+2*count ∧
      (contractionReady code s).indices 16 = source := by
  simp [contractionReady,h.count_eq,h.source_eq,h.convolution_eq]

theorem restored_arguments {count source arena : ℕ} {s : MachineState}
    (h : Caches count source arena s) (code : Program) (hc : s.indices 0 = count) :
    (restored code s).indices 0 = count ∧ (restored code s).indices 15 = source ∧
      (restored code s).indices 17 = arena := by
  simp [restored,h.source_eq,h.arena_eq,hc]

theorem readComplex_frame (before after : ℕ → ℝ) (source out words i : ℕ)
    (hFrame : ∀ x, x < out ∨ out+words ≤ x → after x = before x)
    (hBefore : source+2*i+2 ≤ out ∨ out+words ≤ source+2*i) :
    readComplex after source i = readComplex before source i := by
  apply Complex.ext
  · apply hFrame;omega
  · apply hFrame;omega

theorem controller_high_indices (code : Program) (s : MachineState) (r : ℕ) (hr : 3107 ≤ r) :
    (prefixState s).indices r = s.indices r ∧ (productReady s).indices r = s.indices r ∧
      (contractionReady code s).indices r = s.indices r ∧ (restored code s).indices r = s.indices r := by
  have h0 : r ≠ 0 := by omega
  have h1 : r ≠ 1 := by omega
  have h15 : r ≠ 15 := by omega
  have h16 : r ≠ 16 := by omega
  have h17 : r ≠ 17 := by omega
  have h18 : r ≠ 18 := by omega
  have h3100 : r ≠ 3100 := by omega
  have h3101 : r ≠ 3101 := by omega
  have h3102 : r ≠ 3102 := by omega
  have h3103 : r ≠ 3103 := by omega
  have h3104 : r ≠ 3104 := by omega
  have h3105 : r ≠ 3105 := by omega
  have h3106 : r ≠ 3106 := by omega
  simp [prefixState,productReady,contractionReady,restored,
    Function.update_of_ne h0,Function.update_of_ne h1,Function.update_of_ne h15,
    Function.update_of_ne h16,Function.update_of_ne h17,Function.update_of_ne h18,
    Function.update_of_ne h3100,Function.update_of_ne h3101,Function.update_of_ne h3102,
    Function.update_of_ne h3103,Function.update_of_ne h3104,Function.update_of_ne h3105,
    Function.update_of_ne h3106]

theorem controller_high_registers (s : MachineState) (r : ℕ) (hr : 33 ≤ r) :
    (productReady s).registers r = s.registers r := by
  simp [productReady,Function.update_of_ne (by omega : r ≠ 32)]

end NLAGraeffeProgramCaches
end
