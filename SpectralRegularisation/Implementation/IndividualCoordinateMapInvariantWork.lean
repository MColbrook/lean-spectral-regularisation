module

public import SpectralRegularisation.Implementation.IndividualCoordinateMapStateWork

@[expose] public section

/-! Array meanings for the exact complete-pair complex map. Disjoint
buffers in either order, and a genuinely in-place map, are supported. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualCoordinateMap
open DeterministicSpectralRegularisation NLAComplexSelectionMemory

def transformed (initial : MachineState) (j : ℕ) : ℂ :=
  mapValue (initial.registers 190) (initial.registers 191) (word initial.memory (initial.indices 110201) j)

structure Invariant (initial : MachineState) (done : ℕ) (current : MachineState) : Prop where
  counter : current.indices 110210=done
  one : current.indices 110211=1
  source : current.indices 110213=initial.indices 110201+2*done
  destination : current.indices 110214=initial.indices 110202+2*done
  words : ∀ j,j<done → word current.memory (initial.indices 110202) j=transformed initial j
  memory : ∀ address,address< initial.indices 110202 ∨ initial.indices 110202+2*done ≤ address →
    current.memory address=initial.memory address
  indices : ∀ i,i≠110210 → i≠110211 → i≠110213 → i≠110214 → current.indices i=initial.indices i
  reals : ∀ r,6 ≤ r → current.registers r=initial.registers r

theorem ready_invariant (initial : MachineState) : Invariant initial 0 (ready initial) := by
  constructor
  · simp [ready]
  · simp [ready]
  · simp [ready]
  · simp [ready]
  · intro j hj;omega
  · intro _ _;rfl
  · exact (ready_frames initial).1
  · intro _ _;rfl

theorem Invariant.pc_transfer {initial current : MachineState} {done : ℕ}
    (h : Invariant initial done current) (pc : ℕ) : Invariant initial done {current with pc:=pc} :=
  ⟨h.counter,h.one,h.source,h.destination,h.words,h.memory,h.indices,h.reals⟩

theorem Invariant.source_word {initial current : MachineState} {done : ℕ}
    (h : Invariant initial done current)
    (hLayout : initial.indices 110202+2*initial.indices 110200 ≤ initial.indices 110201 ∨
      initial.indices 110201+2*initial.indices 110200 ≤ initial.indices 110202 ∨
      initial.indices 110201=initial.indices 110202)
    (j : ℕ) (hDone : done ≤ j) (hj : j< initial.indices 110200) :
    word current.memory (initial.indices 110201) j=word initial.memory (initial.indices 110201) j := by
  apply Complex.ext
  · apply h.memory
    rcases hLayout with hLeft|hRight|hSame
    · right;omega
    · left;omega
    · right;omega
  · apply h.memory
    rcases hLayout with hLeft|hRight|hSame
    · right;omega
    · left;omega
    · right;omega

theorem Invariant.body_memory_at {initial current : MachineState} {done : ℕ}
    (h : Invariant initial done current)
    (hLayout : initial.indices 110202+2*initial.indices 110200 ≤ initial.indices 110201 ∨
      initial.indices 110201+2*initial.indices 110200 ≤ initial.indices 110202 ∨
      initial.indices 110201=initial.indices 110202)
    (hDone : done< initial.indices 110200) :
    (bodyResult current).memory=putWord current.memory (initial.indices 110202) done (transformed initial done) := by
  rw [body_memory,h.destination,h.source,h.reals 190 (by decide),h.reals 191 (by decide)]
  have hw : word current.memory (initial.indices 110201+2*done) 0=
      word initial.memory (initial.indices 110201) done := by
    simpa only [word,Nat.mul_zero,Nat.add_zero] using h.source_word hLayout done le_rfl hDone
  rw [hw]
  simp only [putWord,Nat.mul_zero,Nat.add_zero,transformed]

theorem Invariant.next {initial current : MachineState} {done : ℕ}
    (h : Invariant initial done current)
    (hLayout : initial.indices 110202+2*initial.indices 110200 ≤ initial.indices 110201 ∨
      initial.indices 110201+2*initial.indices 110200 ≤ initial.indices 110202 ∨
      initial.indices 110201=initial.indices 110202)
    (hDone : done< initial.indices 110200) : Invariant initial (done+1) (bodyResult current) := by
  have hm:=h.body_memory_at hLayout hDone
  have hv:=body_values current
  have hf:=body_frames current
  constructor
  · exact hv.2.1.trans (congrArg (fun j=>j+1) h.counter)
  · exact hv.2.2.1.trans h.one
  · rw [hv.2.2.2.1,h.source]
    omega
  · rw [hv.2.2.2.2,h.destination]
    omega
  · intro j hj
    rw [hm]
    by_cases hEq : j=done
    · subst j;exact putWord_same _ _ _ _
    · rw [putWord_other _ _ _ _ _ hEq]
      exact h.words j (by omega)
  · intro address ha
    rw [hm,putWord_outside _ _ _ _ _ (by omega) (by omega)]
    exact h.memory address (by omega)
  · intro i h0 h1 h2 h3
    exact (hf.1 i h0 h1 h2 h3).trans (h.indices i h0 h1 h2 h3)
  · intro r hr
    exact (hf.2 r hr).trans (h.reals r hr)

end NLAIndividualCoordinateMap
end
