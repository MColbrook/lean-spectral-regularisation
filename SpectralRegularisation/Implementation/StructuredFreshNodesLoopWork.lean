module

public import SpectralRegularisation.Implementation.StructuredFreshNodesWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredFreshNodesLoop
open DeterministicSpectralRegularisation NLAStructuredFreshNodes

theorem tail_loop (count start destination : ℕ) (original : ℕ → ℝ) (s : MachineState)
    (hpc : s.pc=4) (hCounter : s.indices 1=0) (hCount : s.indices 0=count)
    (hOne : s.indices 2=1) (hInv : Invariant original destination start 0 s) :
    ∃ ticks final, execute tailProgram ticks s=some final ∧ final.pc=13 ∧
      final.memory=memoryBlockWrite original destination (2*count) (tailWord start) ∧
      final.indices 17=destination+2*count ∧ ticks ≤ 9*count+1 := by
  have hBody : ∀ (j : ℕ) (a : MachineState), j<count → a.pc=4 → a.indices 1=j →
      a.indices 0=count → a.indices 2=1 → Invariant original destination start j a →
      ∃ t b, execute tailProgram t {a with pc:=5}=some b ∧ t ≤ 7 ∧ b.pc=12 ∧
        b.indices 1=j ∧ b.indices 0=count ∧ b.indices 2=1 ∧
        Invariant original destination start (j+1) (countedLoopBump b 1 2 4) := by
    intro j a hj hp hc hl ho hi
    let b := roundState {a with pc:=5}
    have he := tail_body {a with pc:=5} rfl ho hi.zero hi.seventeen
    refine ⟨7,b,he,le_rfl,rfl,?_,?_,?_,?_⟩
    · simpa [b,roundState] using hc
    · simpa [b,roundState] using hl
    · simpa [b,roundState] using ho
    · exact round_invariant original destination start j {a with pc:=5} hc ho
        ⟨hi.start_eq,hi.pointer,hi.zero,hi.seventeen,hi.memory_eq⟩
  obtain ⟨ticks,final,he,hp,hc,hl,ho,hi,ht⟩ := countedLoop_execution tailProgram
    1 0 2 4 5 12 13 count 7 (by decide) (by decide) rfl rfl
    (Invariant original destination start) hBody count 0 s (by omega) hpc hCounter hCount hOne hInv
  exact ⟨ticks,final,he,hp,hi.memory_eq,hi.pointer,by omega⟩

def ready (s : MachineState) : MachineState :=
  {s with
    pc:=4
    indices:=Function.update (Function.update s.indices 1 0) 2 1
    registers:=Function.update (Function.update s.registers 1 0) 4 17}

theorem tail_setup (s : MachineState) (hpc : s.pc=0) :
    execute tailProgram 4 s=some (ready s) := by
  simp [execute,step,tailProgram,hpc,ready]

/-- Actual fixed14-entry tail construction. Count0 is the number of new nodes,
start14 is their first label, destination17 is an ordinary word pointer. -/
theorem tailProgram_correct (count start destination : ℕ) (s : MachineState) (hpc : s.pc=0)
    (hCount : s.indices 0=count) (hStart : s.indices 14=start) (hDestination : s.indices 17=destination) :
    ∃ ticks final, execute tailProgram ticks s=some final ∧ Halted tailProgram final ∧
      final.pc=13 ∧ ticks ≤ 9*count+5 ∧
      (∀ j<count, final.memory (destination+2*j)=(17:ℝ)+(start+j:ℕ) ∧
        final.memory (destination+2*j+1)=0) ∧
      (∀ x, x<destination ∨ destination+2*count ≤ x → final.memory x=s.memory x) ∧
      final.indices 17=destination+2*count ∧
      (∀ i, 18 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 5 ≤ i → final.registers i=s.registers i) := by
  have hInv : Invariant s.memory destination start 0 (ready s) := by
    constructor
    · simpa [ready] using hStart
    · simpa [ready] using hDestination
    · simp [ready]
    · simp [ready]
    · simp [ready,memoryBlockWrite_zero]
  obtain ⟨ticks,final,he,hp,hm,hPointer,ht⟩ :=
    tail_loop count start destination s.memory (ready s) rfl (by simp [ready])
      (by simpa [ready] using hCount) (by simp [ready]) hInv
  have heAll : execute tailProgram (4+ticks) s=some final := by
    rw [execute_add,tail_setup s hpc,Option.bind_some];exact he
  refine ⟨4+ticks,final,heAll,?_,hp,by omega,?_,?_,hPointer,?_,?_⟩
  · simp [Halted,hp,tailProgram]
  · intro j hj
    constructor
    · rw [hm,memoryBlockWrite_inside s.memory destination (2*count) (tailWord start) (2*j) (by omega)]
      exact tailWord_even start j
    · have hAddr : destination+2*j+1=destination+(2*j+1) := by omega
      rw [hm,hAddr,memoryBlockWrite_inside s.memory destination (2*count) (tailWord start) (2*j+1) (by omega)]
      exact tailWord_odd start j
  · intro x hx
    rw [hm]
    exact memoryBlockWrite_outside s.memory destination (2*count) (tailWord start) x hx
  · exact execute_keeps_large_indices tailProgram 18 (4+ticks) s final tailProgram_index_writes heAll
  · exact NLARealRegisterFrames.execute_keeps_large_reals tailProgram 5 (4+ticks) s final tailProgram_real_writes heAll

theorem tailProgram_in_caller (before after : Program) (stop : Instruction)
    (count start destination : ℕ) (s : MachineState) (hpc : s.pc=before.length)
    (hCount : s.indices 0=count) (hStart : s.indices 14=start) (hDestination : s.indices 17=destination) :
    ∃ ticks final, execute (embedProgram before tailProgram after stop) ticks s=some final ∧
      (embedProgram before tailProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+13 ∧ ticks ≤ 9*count+5 ∧
      (∀ j<count, final.memory (destination+2*j)=(17:ℝ)+(start+j:ℕ) ∧
        final.memory (destination+2*j+1)=0) ∧
      (∀ x, x<destination ∨ destination+2*count ≤ x → final.memory x=s.memory x) ∧
      final.indices 17=destination+2*count ∧
      (∀ i, 18 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 5 ≤ i → final.registers i=s.registers i) := by
  let source : MachineState := {s with pc:=0}
  obtain ⟨ticks,result,he,hh,hp,ht,hw,hm,hPointer,hi,hr⟩ :=
    tailProgram_correct count start destination source rfl hCount hStart hDestination
  have hInitial : relocateState before.length source=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before tailProgram after stop ticks source result he
  rw [hInitial] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,embedProgram_halt_target before tailProgram after stop result hh,
    congrArg (before.length+·) hp,ht,hw,hm,hPointer,hi,hr⟩

end NLAStructuredFreshNodesLoop

