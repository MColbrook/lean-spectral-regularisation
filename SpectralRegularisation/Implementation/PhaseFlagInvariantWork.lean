module

public import SpectralRegularisation.Implementation.PhaseFlagRowExecutionWork
public import SpectralRegularisation.Implementation.PhaseExclusionFlagsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseFlagInvariant
open DeterministicSpectralRegularisation NLAPhaseExclusionFlags NLAPhaseFlagWrite
open NLAScalarNodeAvoidance

structure Persistent (initial : MachineState) (M count source base : ℕ) (D : ℝ)
    (s : MachineState) : Prop where
  bound : s.indices 37000=M
  source_eq : s.indices 37020=source
  base_eq : s.indices 37021=base
  count_eq : s.indices 37023=count
  one : s.indices 37026=1
  scale : s.registers 31=D
  indicesFrame : ∀ i : ℕ, 37100 ≤ i → s.indices i=initial.indices i
  registersFrame : ∀ r : ℕ, 31 ≤ r → s.registers r=initial.registers r

def MemoryFrame (initial : MachineState) (M base : ℕ) (s : MachineState) : Prop :=
  ∀ z : ℕ, z<base ∨ base+(M+1)≤z → s.memory z=initial.memory z

def Invariant (initial : MachineState) (M count source base : ℕ) (D : ℝ)
    (a b : ℕ → ℂ) (j : ℕ) (s : MachineState) : Prop :=
  Persistent initial M count source base D s ∧ MemoryFrame initial M base s ∧
  ∃ E : Finset ℕ, E.card≤j ∧ FlagWords M base E s.memory ∧ UnmarkedPass D M j a b E

theorem persistent_same_data (initial s t : MachineState) (M count source base : ℕ) (D : ℝ)
    (h : Persistent initial M count source base D s)
    (hi : t.indices=s.indices) (hr : t.registers=s.registers) :
    Persistent initial M count source base D t := by
  constructor
  · simpa only [hi] using h.bound
  · simpa only [hi] using h.source_eq
  · simpa only [hi] using h.base_eq
  · simpa only [hi] using h.count_eq
  · simpa only [hi] using h.one
  · simpa only [hr] using h.scale
  · simpa only [hi] using h.indicesFrame
  · simpa only [hr] using h.registersFrame

theorem invariant_same_data (initial s t : MachineState) (M count source base j : ℕ) (D : ℝ)
    (a b : ℕ → ℂ) (h : Invariant initial M count source base D a b j s)
    (hi : t.indices=s.indices) (hr : t.registers=s.registers) (hm : t.memory=s.memory) :
    Invariant initial M count source base D a b j t := by
  obtain ⟨hp,hframe,E,hcard,hwords,hpasses⟩:=h
  refine ⟨persistent_same_data initial s t M count source base D hp hi hr,?_,E,hcard,?_,hpasses⟩
  · intro z hz;simpa only [hm] using hframe z hz
  · simpa only [hm] using hwords

theorem persistent_after_row (initial s f : MachineState) (M count source base : ℕ) (D : ℝ)
    (h : Persistent initial M count source base D s)
    (hi : ∀ i : ℕ, 5 ≤ i → i≠37001 → i≠37024 → i≠37025 → f.indices i=s.indices i)
    (hr : ∀ r : ℕ, 31 ≤ r → f.registers r=s.registers r) :
    Persistent initial M count source base D f := by
  constructor
  · exact (hi 37000 (by omega) (by decide) (by decide) (by decide)).trans h.bound
  · exact (hi 37020 (by omega) (by decide) (by decide) (by decide)).trans h.source_eq
  · exact (hi 37021 (by omega) (by decide) (by decide) (by decide)).trans h.base_eq
  · exact (hi 37023 (by omega) (by decide) (by decide) (by decide)).trans h.count_eq
  · exact (hi 37026 (by omega) (by decide) (by decide) (by decide)).trans h.one
  · exact (hr 31 (by omega)).trans h.scale
  · intro i hn
    exact (hi i (by omega) (by omega) (by omega) (by omega)).trans (h.indicesFrame i hn)
  · intro r hn;exact (hr r hn).trans (h.registersFrame r hn)

theorem persistent_after_bump (initial s : MachineState) (M count source base : ℕ) (D : ℝ)
    (h : Persistent initial M count source base D s) :
    Persistent initial M count source base D (countedLoopBump s 37022 37026 15) := by
  constructor
  · simpa [countedLoopBump] using h.bound
  · simpa [countedLoopBump] using h.source_eq
  · simpa [countedLoopBump] using h.base_eq
  · simpa [countedLoopBump] using h.count_eq
  · simpa [countedLoopBump] using h.one
  · exact h.scale
  · intro i hn
    simpa [countedLoopBump,Function.update_of_ne (by omega : i≠37022)] using h.indicesFrame i hn
  · exact h.registersFrame

theorem source_word (initial s : MachineState) (M count source base j k : ℕ)
    (hframe : MemoryFrame initial M base s) (hBefore : source+4*count≤base)
    (hj : j<count) (hk : k<4) : s.memory (source+4*j+k)=initial.memory (source+4*j+k) := by
  apply hframe
  left
  omega

theorem invariant_next (initial s f : MachineState) (M count source base j q : ℕ) (D : ℝ)
    (a b : ℕ → ℂ) (h : Invariant initial M count source base D a b j s)
    (hnode : ∀ k : ℕ, k≤M → (k≠q ∨ f.indices 37001=0) →
      trialThreshold D (a j)≤‖trialValue D k (a j) (b j)‖)
    (hm : f.memory=markedMemory s.memory base q (f.indices 37001))
    (hout : ∀ z : ℕ, z<base ∨ base+(M+1)≤z → f.memory z=s.memory z)
    (hi : ∀ i : ℕ, 5 ≤ i → i≠37001 → i≠37024 → i≠37025 → f.indices i=s.indices i)
    (hr : ∀ r : ℕ, 31 ≤ r → f.registers r=s.registers r) :
    Invariant initial M count source base D a b (j+1) (countedLoopBump f 37022 37026 15) := by
  obtain ⟨hp,hframe,E,hcard,hwords,hpasses⟩:=h
  refine ⟨persistent_after_bump initial f M count source base D (persistent_after_row initial s f M count source base D hp hi hr),?_,extendExclusions E q (f.indices 37001),?_,?_,?_⟩
  · intro z hz
    exact (hout z hz).trans (hframe z hz)
  · exact (extend_card E q (f.indices 37001)).trans (by omega)
  · change FlagWords M base (extendExclusions E q (f.indices 37001)) f.memory
    rw [hm]
    exact update_words M base q (f.indices 37001) E s.memory hwords
  · exact unmarked_next D M j q (f.indices 37001) a b E hpasses hnode

end NLAPhaseFlagInvariant
