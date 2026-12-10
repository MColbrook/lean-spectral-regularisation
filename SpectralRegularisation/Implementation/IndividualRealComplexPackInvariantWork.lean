module

public import SpectralRegularisation.Implementation.IndividualRealComplexPackStateWork

@[expose] public section

/-! Prefix-safe meanings for ordinary real inputs and interleaved outputs. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualRealComplexPack
open DeterministicSpectralRegularisation NLAComplexSelectionMemory

structure Invariant (initial : MachineState) (done : ℕ) (current : MachineState) : Prop where
  counter : current.indices 110310=done
  one : current.indices 110311=1
  source : current.indices 110313=initial.indices 110301+done
  destination : current.indices 110314=initial.indices 110302+2*done
  zero : current.registers 1=0
  words : ∀ j,j < done →
    word current.memory (initial.indices 110302) j=(initial.memory (initial.indices 110301+j):ℂ)
  memory : ∀ address,address < initial.indices 110302 ∨ initial.indices 110302+2*done ≤ address →
    current.memory address=initial.memory address
  indices : ∀ i,i≠110310 → i≠110311 → i≠110313 → i≠110314 → current.indices i=initial.indices i
  reals : ∀ r,2 ≤ r → current.registers r=initial.registers r

theorem ready_invariant (initial : MachineState) : Invariant initial 0 (ready initial) := by
  constructor
  · simp [ready]
  · simp [ready]
  · simp [ready]
  · simp [ready]
  · simp [ready]
  · intro j hj;omega
  · intro _ _;rfl
  · exact (ready_frames initial).1
  · exact (ready_frames initial).2

theorem Invariant.pc_transfer {initial current : MachineState} {done : ℕ}
    (h : Invariant initial done current) (pc : ℕ) : Invariant initial done {current with pc:=pc} :=
  ⟨h.counter,h.one,h.source,h.destination,h.zero,h.words,h.memory,h.indices,h.reals⟩

theorem Invariant.source_real {initial current : MachineState} {done : ℕ}
    (h : Invariant initial done current)
    (hLayout : initial.indices 110302+2*initial.indices 110300 ≤ initial.indices 110301 ∨
      initial.indices 110301+initial.indices 110300 ≤ initial.indices 110302)
    (hDone : done < initial.indices 110300) :
    current.memory (current.indices 110313)=initial.memory (initial.indices 110301+done) := by
  rw [h.source]
  apply h.memory
  rcases hLayout with hLeft|hRight
  · right;omega
  · left;omega

theorem Invariant.body_memory_at {initial current : MachineState} {done : ℕ}
    (h : Invariant initial done current)
    (hLayout : initial.indices 110302+2*initial.indices 110300 ≤ initial.indices 110301 ∨
      initial.indices 110301+initial.indices 110300 ≤ initial.indices 110302)
    (hDone : done < initial.indices 110300) :
    (bodyResult current).memory=putWord current.memory (initial.indices 110302) done
      (initial.memory (initial.indices 110301+done):ℂ) := by
  change putWord current.memory (current.indices 110314) 0 (current.memory (current.indices 110313):ℂ)=_
  rw [h.destination,h.source_real hLayout hDone]
  simp only [putWord,Nat.mul_zero,Nat.add_zero]

theorem Invariant.next {initial current : MachineState} {done : ℕ}
    (h : Invariant initial done current)
    (hLayout : initial.indices 110302+2*initial.indices 110300 ≤ initial.indices 110301 ∨
      initial.indices 110301+initial.indices 110300 ≤ initial.indices 110302)
    (hDone : done < initial.indices 110300) : Invariant initial (done+1) (bodyResult current) := by
  have hm:=h.body_memory_at hLayout hDone
  have hv:=body_values current
  have hf:=body_frames current
  constructor
  · exact hv.2.1.trans (congrArg (fun j=>j+1) h.counter)
  · exact hv.2.2.1.trans h.one
  · rw [hv.2.2.2.1,h.source]
    omega
  · rw [hv.2.2.2.2.1,h.destination]
    omega
  · exact hv.2.2.2.2.2.trans h.zero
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

end NLAIndividualRealComplexPack
end
