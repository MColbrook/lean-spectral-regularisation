module

public import SpectralRegularisation.Implementation.SourceAuxiliaryNodeProgramWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceAuxiliaryNodeLoop
open DeterministicSpectralRegularisation NLASourceAuxiliaryNodeProgram

theorem node_loop (n destination : ℕ) (offset : ℝ) (original : ℕ → ℝ) (s : MachineState)
    (hpc : s.pc=4) (hCounter : s.indices 1=0) (hCount : s.indices 0=n)
    (hOne : s.indices 2=1) (hInv : Invariant original destination n offset 0 s) :
    ∃ ticks final, execute nodeProgram ticks s=some final ∧ final.pc=13 ∧
      final.memory=memoryBlockWrite original destination (2*n) (nodeWord n offset) ∧
      final.indices 17=destination+2*n ∧ ticks ≤ 9*n+1 := by
  have hBody : ∀ (j : ℕ) (a : MachineState), j<n → a.pc=4 → a.indices 1=j →
      a.indices 0=n → a.indices 2=1 → Invariant original destination n offset j a →
      ∃ t b, execute nodeProgram t {a with pc:=5}=some b ∧ t ≤ 7 ∧ b.pc=12 ∧
        b.indices 1=j ∧ b.indices 0=n ∧ b.indices 2=1 ∧
        Invariant original destination n offset (j+1) (countedLoopBump b 1 2 4) := by
    intro j a hj hp hc hl ho hi
    have hn : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
    have hD : a.registers 7≠0 := by rw [hi.denominator];exact hn
    let b := roundState {a with pc:=5}
    have he := node_body {a with pc:=5} rfl ho hi.zero hD
    refine ⟨7,b,he,le_rfl,rfl,?_,?_,?_,?_⟩
    · simpa [b,roundState] using hc
    · simpa [b,roundState] using hl
    · simpa [b,roundState] using ho
    · exact round_invariant original destination n j offset {a with pc:=5} hc ho
        ⟨hi.pointer,hi.zero,hi.denominator,hi.offset_eq,hi.memory_eq⟩
  obtain ⟨ticks,final,he,hp,hc,hl,ho,hi,ht⟩ := countedLoop_execution nodeProgram
    1 0 2 4 5 12 13 n 7 (by decide) (by decide) rfl rfl
    (Invariant original destination n offset) hBody n 0 s (by omega) hpc hCounter hCount hOne hInv
  exact ⟨ticks,final,he,hp,hi.memory_eq,hi.pointer,by omega⟩

def ready (s : MachineState) : MachineState :=
  {s with
    pc:=4
    indices:=Function.update (Function.update s.indices 1 0) 2 1
    registers:=Function.update (Function.update s.registers 1 0) 7 ((s.indices 0:ℕ):ℝ)}

theorem node_setup (s : MachineState) (hpc : s.pc=0) :
    execute nodeProgram 4 s=some (ready s) := by
  simp [execute,step,nodeProgram,hpc,ready]

/-- Actual fixed14-entry divided auxiliary-node construction. For n=0 the
division instruction is never reached; no nonzero denominator input is needed. -/
theorem nodeProgram_correct (n destination : ℕ) (offset : ℝ) (s : MachineState) (hpc : s.pc=0)
    (hCount : s.indices 0=n) (hOffset : s.registers 8=offset) (hDestination : s.indices 17=destination) :
    ∃ ticks final, execute nodeProgram ticks s=some final ∧ Halted nodeProgram final ∧
      final.pc=13 ∧ ticks ≤ 9*n+5 ∧
      (∀ j<n, final.memory (destination+2*j)=offset+(j:ℝ)/(n:ℝ) ∧
        final.memory (destination+2*j+1)=0) ∧
      (∀ x, x<destination ∨ destination+2*n ≤ x → final.memory x=s.memory x) ∧
      final.indices 17=destination+2*n ∧
      (∀ i, 18 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i=s.registers i) := by
  have hInv : Invariant s.memory destination n offset 0 (ready s) := by
    constructor
    · simpa [ready] using hDestination
    · simp [ready]
    · simp [ready,hCount]
    · simpa [ready] using hOffset
    · simp [ready,memoryBlockWrite_zero]
  obtain ⟨ticks,final,he,hp,hm,hPointer,ht⟩ :=
    node_loop n destination offset s.memory (ready s) rfl (by simp [ready])
      (by simpa [ready] using hCount) (by simp [ready]) hInv
  have heAll : execute nodeProgram (4+ticks) s=some final := by
    rw [execute_add,node_setup s hpc,Option.bind_some]
    exact he
  refine ⟨4+ticks,final,heAll,?_,hp,by omega,?_,?_,hPointer,?_,?_⟩
  · simp [Halted,hp,nodeProgram]
  · intro j hj
    constructor
    · rw [hm,memoryBlockWrite_inside s.memory destination (2*n) (nodeWord n offset) (2*j) (by omega)]
      exact nodeWord_even n j offset
    · have hAddress : destination+2*j+1=destination+(2*j+1) := by omega
      rw [hm,hAddress,memoryBlockWrite_inside s.memory destination (2*n) (nodeWord n offset) (2*j+1) (by omega)]
      exact nodeWord_odd n j offset
  · intro x hx
    rw [hm]
    exact memoryBlockWrite_outside s.memory destination (2*n) (nodeWord n offset) x hx
  · exact execute_keeps_large_indices nodeProgram 18 (4+ticks) s final nodeProgram_index_writes heAll
  · exact NLARealRegisterFrames.execute_keeps_large_reals nodeProgram 8 (4+ticks) s final nodeProgram_real_writes heAll

theorem nodeProgram_in_caller (before after : Program) (stop : Instruction)
    (n destination : ℕ) (offset : ℝ) (s : MachineState) (hpc : s.pc=before.length)
    (hCount : s.indices 0=n) (hOffset : s.registers 8=offset) (hDestination : s.indices 17=destination) :
    ∃ ticks final, execute (embedProgram before nodeProgram after stop) ticks s=some final ∧
      (embedProgram before nodeProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+13 ∧ ticks ≤ 9*n+5 ∧
      (∀ j<n, final.memory (destination+2*j)=offset+(j:ℝ)/(n:ℝ) ∧
        final.memory (destination+2*j+1)=0) ∧
      (∀ x, x<destination ∨ destination+2*n ≤ x → final.memory x=s.memory x) ∧
      final.indices 17=destination+2*n ∧
      (∀ i, 18 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i=s.registers i) := by
  let source : MachineState := {s with pc:=0}
  obtain ⟨ticks,result,he,hh,hp,ht,hw,hm,hPointer,hi,hr⟩ :=
    nodeProgram_correct n destination offset source rfl hCount hOffset hDestination
  have hInitial : relocateState before.length source=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before nodeProgram after stop ticks source result he
  rw [hInitial] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,embedProgram_halt_target before nodeProgram after stop result hh,
    congrArg (before.length+·) hp,ht,hw,hm,hPointer,hi,hr⟩

end NLASourceAuxiliaryNodeLoop
