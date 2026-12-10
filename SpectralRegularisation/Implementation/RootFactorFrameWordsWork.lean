module

public import SpectralRegularisation.Implementation.RootFactorFrameProgramWork

@[expose] public section

/-! Two charged natural-pointer stores into a saved recursive frame.
Static offsets 8 and 10 will respectively record normalized factor sources
and the first child's root source/frontier. There is no real-to-index opcode:
the forward conversion is the permitted indexToReal instruction. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFactorFrameWords
open DeterministicSpectralRegularisation

def storePairProgram (offset left right : ℕ) : Program := [
  .indexLiteral 33516 offset 1,.indexAdd 33516 33510 33516 2,
  .indexToReal 0 left 3,.write 33516 0 4,.indexLiteral 33517 1 5,
  .indexAdd 33516 33516 33517 6,.indexToReal 0 right 7,.write 33516 0 8,.halt]

def storedPair (offset left right : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc:=8,
    indices:=Function.update (Function.update (Function.update s.indices 33516 (s.indices 33510+offset)) 33517 1) 33516 (s.indices 33510+offset+1),
    registers:=Function.update s.registers 0 (s.indices right:ℝ),
    memory:=Function.update (Function.update s.memory (s.indices 33510+offset) (s.indices left:ℝ))
      (s.indices 33510+offset+1) (s.indices right:ℝ)}

theorem storePair_length (offset left right : ℕ) : (storePairProgram offset left right).length=9 := rfl

theorem storePair_execute (offset left right : ℕ)
    (hLeft : left∉[33516,33517]) (hRight : right∉[33516,33517])
    (initial : MachineState) (hpc : initial.pc=0) :
    execute (storePairProgram offset left right) 8 initial=some (storedPair offset left right initial) ∧
      Halted (storePairProgram offset left right) (storedPair offset left right initial) := by
  have hl16 : left≠33516 := by intro h;apply hLeft;simp [h]
  have hr16 : right≠33516 := by intro h;apply hRight;simp [h]
  have hr17 : right≠33517 := by intro h;apply hRight;simp [h]
  constructor
  · simp [execute,step,storePairProgram,storedPair,hpc,hl16,hr16,hr17,Nat.add_assoc]
  · rfl

theorem storePair_words (offset left right : ℕ) (s : MachineState) :
    (storedPair offset left right s).memory (s.indices 33510+offset)=(s.indices left:ℝ) ∧
      (storedPair offset left right s).memory (s.indices 33510+offset+1)=(s.indices right:ℝ) := by
  simp [storedPair,show s.indices 33510+offset≠s.indices 33510+offset+1 by omega]

theorem storePair_frames (offset left right : ℕ) (s : MachineState) :
    (∀ x,x≠s.indices 33510+offset → x≠s.indices 33510+offset+1 →
      (storedPair offset left right s).memory x=s.memory x) ∧
      (∀ i,i≠33516 → i≠33517 → (storedPair offset left right s).indices i=s.indices i) ∧
      (∀ i,1 ≤ i → (storedPair offset left right s).registers i=s.registers i) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx hy
    simp [storedPair,Function.update_of_ne hx,Function.update_of_ne hy]
  · intro i hi hj
    simp [storedPair,Function.update_of_ne hi,Function.update_of_ne hj]
  · intro i hi
    simp [storedPair,Function.update_of_ne (by omega : i≠0)]

theorem storePair_preserves_other_frame_words (offset left right base : ℕ) (s : MachineState)
    (hBase : s.indices 33510=base) (i : ℕ) (hi : i≠offset) (hj : i≠offset+1) :
    (storedPair offset left right s).memory (base+i)=s.memory (base+i) := by
  apply (storePair_frames offset left right s).1
  · rw [hBase];omega
  · rw [hBase];omega

theorem storePair_in_caller (before after : Program) (stop : Instruction) (offset left right : ℕ)
    (hLeft : left∉[33516,33517]) (hRight : right∉[33516,33517])
    (initial : MachineState) (hpc : initial.pc=before.length) :
    execute (embedProgram before (storePairProgram offset left right) after stop) 8 initial=
      some (relocateState before.length (storedPair offset left right {initial with pc:=0})) ∧
      (embedProgram before (storePairProgram offset left right) after stop)[(relocateState before.length (storedPair offset left right {initial with pc:=0})).pc]?=some stop := by
  obtain ⟨hRun,hHalt⟩:=storePair_execute offset left right hLeft hRight {initial with pc:=0} rfl
  have hStart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have h:=embedProgram_execute before (storePairProgram offset left right) after stop 8 {initial with pc:=0}
    (storedPair offset left right {initial with pc:=0}) hRun
  rw [hStart] at h
  exact ⟨h,embedProgram_halt_target before _ after stop _ hHalt⟩

end NLARootFactorFrameWords
end
