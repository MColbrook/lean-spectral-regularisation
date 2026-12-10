module

public import SpectralRegularisation

@[expose] public section

noncomputable section
namespace NLAIdentityPaddingDiagonal
open DeterministicSpectralRegularisation

def diagonalAddress (base order i : ℕ) : ℕ := base+2*(order+1)*i

theorem diagonalAddress_strictMono (base order : ℕ) : StrictMono (diagonalAddress base order) := by
  intro i j hij
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij (by omega)) base

/-- Fill precisely the new real diagonal words after ordinary zero-padding.
Input0=padded order,1=old order,17=matrix base. All imaginary words stay framed. -/
def diagonalProgram : Program := [
  .indexLiteral 7 0 1,
  .indexLiteral 3 1 2,
  .indexLiteral 4 2 3,
  .indexAdd 5 0 3 4,
  .indexMul 5 5 4 5,
  .indexMul 6 1 5 6,
  .indexAdd 6 17 6 7,
  .indexAdd 2 1 7 8,
  .literal 0 1 9,
  .indexBranchLT 2 0 10 13,
  .write 6 0 11,
  .indexAdd 6 6 5 12,
  .indexAdd 2 2 3 9,
  .halt]

theorem diagonalProgram_length : diagonalProgram.length = 14 := rfl

def writtenWord (s : MachineState) : MachineState :=
  {s with
    pc := 12
    indices := Function.update s.indices 6 (s.indices 6+s.indices 5)
    memory := Function.update s.memory (s.indices 6) (s.registers 0)}

theorem writtenWord_execute (s : MachineState) (hpc : s.pc = 10) :
    execute diagonalProgram 2 s = some (writtenWord s) := by
  simp [execute,step,diagonalProgram,hpc,writtenWord]

structure DiagonalData (initial : MachineState) (base order start j : ℕ)
    (memory : ℕ → ℝ) (indices : ℕ → ℕ) (registers : ℕ → ℝ) : Prop where
  pointer : indices 6 = diagonalAddress base order j
  stride : indices 5 = 2*(order+1)
  words : ∀ i, start ≤ i → i < j → memory (diagonalAddress base order i) = 1
  frame : ∀ a, (∀ i, start ≤ i → i < j → a ≠ diagonalAddress base order i) → memory a = initial.memory a
  indicesFrame : ∀ i, i ∉ [2,3,4,5,6,7] → indices i = initial.indices i
  registersFrame : ∀ i, 1 ≤ i → registers i = initial.registers i
  one : registers 0 = 1
  progress : start ≤ j

abbrev DiagonalInv (initial : MachineState) (base order start j : ℕ) (s : MachineState) : Prop :=
  DiagonalData initial base order start j s.memory s.indices s.registers

theorem diagonalInv_next (initial s : MachineState) (base order start j : ℕ)
    (h : DiagonalInv initial base order start j s) :
    DiagonalInv initial base order start (j+1) (countedLoopBump (writtenWord s) 2 3 9) := by
  constructor
  · change Function.update (writtenWord s).indices 2
      ((writtenWord s).indices 2+(writtenWord s).indices 3) 6 = _
    rw [Function.update_of_ne (by decide : (6:ℕ) ≠ 2)]
    simp [writtenWord,h.pointer,h.stride,diagonalAddress] <;> ring
  · simp [countedLoopBump,writtenWord,h.stride]
  · intro i hStart hi
    change Function.update s.memory (s.indices 6) (s.registers 0) (diagonalAddress base order i) = 1
    rw [h.pointer,h.one]
    by_cases hEq : i = j
    · simp [hEq]
    · have hAddress : diagonalAddress base order i ≠ diagonalAddress base order j :=
        fun he => hEq ((diagonalAddress_strictMono base order).injective he)
      rw [Function.update_of_ne hAddress]
      exact h.words i hStart (by omega)
  · intro a ha
    change Function.update s.memory (s.indices 6) (s.registers 0) a = initial.memory a
    rw [Function.update_of_ne (by rw [h.pointer];exact ha j h.progress (by omega))]
    exact h.frame a (by intro i hStart hi;exact ha i hStart (by omega))
  · intro i hi
    change Function.update (writtenWord s).indices 2
      ((writtenWord s).indices 2+(writtenWord s).indices 3) i = _
    rw [Function.update_of_ne (by simp_all)]
    change Function.update s.indices 6 (s.indices 6+s.indices 5) i = _
    rw [Function.update_of_ne (by simp_all)]
    exact h.indicesFrame i hi
  · exact h.registersFrame
  · exact h.one
  · exact h.progress.trans (Nat.le_succ j)

theorem diagonal_loop (initial s : MachineState) (base order start : ℕ) (hLe : start ≤ order)
    (hpc : s.pc = 9) (hCounter : s.indices 2 = start) (hOrder : s.indices 0 = order)
    (hOne : s.indices 3 = 1) (hInv : DiagonalInv initial base order start start s) :
    ∃ t final, execute diagonalProgram t s = some final ∧ final.pc = 13 ∧
      DiagonalInv initial base order start order final ∧ t ≤ 4*(order-start)+1 := by
  have hBody : ∀ (j : ℕ) (state : MachineState), j < order → state.pc = 9 →
      state.indices 2 = j → state.indices 0 = order → state.indices 3 = 1 →
      DiagonalInv initial base order start j state →
      ∃ t next, execute diagonalProgram t {state with pc := 10} = some next ∧
        t ≤ 2 ∧ diagonalProgram[next.pc]? = some (.indexAdd 2 2 3 9) ∧
        next.indices 2 = j ∧ next.indices 0 = order ∧ next.indices 3 = 1 ∧
        DiagonalInv initial base order start (j+1) (countedLoopBump next 2 3 9) := by
    intro j state hj hp hc hn ho h
    refine ⟨2,writtenWord {state with pc := 10},writtenWord_execute _ rfl,
      by omega,rfl,?_,?_,?_,diagonalInv_next initial {state with pc := 10} base order start j h⟩
    · simpa [writtenWord] using hc
    · simpa [writtenWord] using hn
    · simpa [writtenWord] using ho
  obtain ⟨t,final,he,hp,hc,hn,ho,hi,ht⟩ := countedLoop_execution_at diagonalProgram
    2 0 3 9 10 13 order 2 (by decide) (by decide) rfl (DiagonalInv initial base order start)
    hBody (order-start) start s (by omega) hpc hCounter hOrder hOne hInv
  exact ⟨t,final,he,hp,hi,by omega⟩

def ready (s : MachineState) : MachineState :=
  let stride := 2*(s.indices 0+1)
  {s with
    pc := 9
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.indices 7 0) 3 1) 4 2) 5 stride)
      6 (s.indices 17+stride*s.indices 1)) 2 (s.indices 1)
    registers := Function.update s.registers 0 1}

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute diagonalProgram 9 s = some (ready s) := by
  simp [execute,step,diagonalProgram,hpc,ready,Nat.mul_comm]

theorem diagonalProgram_correct (order start base : ℕ) (hLe : start ≤ order) (s : MachineState)
    (hpc : s.pc = 0) (hOrder : s.indices 0 = order) (hStart : s.indices 1 = start)
    (hBase : s.indices 17 = base) :
    ∃ t final, execute diagonalProgram t s = some final ∧ Halted diagonalProgram final ∧
      final.pc = 13 ∧ t ≤ 4*(order-start)+10 ∧
      (∀ i, start ≤ i → i < order → final.memory (diagonalAddress base order i) = 1) ∧
      (∀ a, (∀ i, start ≤ i → i < order → a ≠ diagonalAddress base order i) → final.memory a = s.memory a) ∧
      (∀ i, 8 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = s.registers i) := by
  have hInv : DiagonalInv s base order start start (ready s) := by
    constructor
    · simp [ready,hBase,hOrder,hStart,diagonalAddress]
    · simp [ready,hOrder]
    · intro i h0 h1;omega
    · intro a ha;rfl
    · intro i hi
      simp only [List.mem_cons,not_or] at hi
      simp_all [ready]
    · intro i hi
      simp [ready,Function.update_of_ne (by omega : i ≠ 0)]
    · simp [ready]
    · omega
  obtain ⟨t,final,he,hp,hi,ht⟩ := diagonal_loop s (ready s) base order start hLe rfl
    (by simp [ready,hStart]) (by simp [ready,hOrder]) (by simp [ready]) hInv
  refine ⟨9+t,final,?_,?_,hp,by omega,hi.words,hi.frame,?_,hi.registersFrame⟩
  · rw [execute_add,setup_execute s hpc,Option.bind_some,he]
  · change diagonalProgram[final.pc]? = some .halt
    rw [hp]
    rfl
  · intro i hI
    exact hi.indicesFrame i (by simp;omega)

theorem diagonalProgram_in_caller (before after : Program) (stop : Instruction)
    (order start base : ℕ) (hLe : start ≤ order) (s : MachineState)
    (hpc : s.pc = before.length) (hOrder : s.indices 0 = order) (hStart : s.indices 1 = start)
    (hBase : s.indices 17 = base) :
    ∃ t final, execute (embedProgram before diagonalProgram after stop) t s = some final ∧
      (embedProgram before diagonalProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+13 ∧ t ≤ 4*(order-start)+10 ∧
      (∀ i, start ≤ i → i < order → final.memory (diagonalAddress base order i) = 1) ∧
      (∀ a, (∀ i, start ≤ i → i < order → a ≠ diagonalAddress base order i) → final.memory a = s.memory a) ∧
      (∀ i, 8 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = s.registers i) := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨t,result,he,hh,hp,ht,hw,hm,hi,hr⟩ := diagonalProgram_correct order start base hLe source rfl hOrder hStart hBase
  have hInitial : relocateState before.length source = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before diagonalProgram after stop t source result he
  rw [hInitial] at hTrace
  exact ⟨t,relocateState before.length result,hTrace,
    embedProgram_halt_target before diagonalProgram after stop result hh,
    congrArg (before.length+·) hp,ht,hw,hm,hi,hr⟩

end NLAIdentityPaddingDiagonal
