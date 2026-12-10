module

public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

/-! Actual repeated complex-word output for a cluster of roots.
Inputs are count0, base16 and constant(real8,real9). The output array is live
storage: exactly the requested N complex words are written. No address-gap
clearing or supplied output table/trace is used. Ordinary field/index steps
and the existing finite-execution/caller APIs are reused with attribution. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexConstantFill
open DeterministicSpectralRegularisation NLAPolynomialDegree

def fillProgram : Program := [
  .indexLiteral 1 0 1,.indexLiteral 2 1 2,.indexAdd 3 16 1 3,
  .indexBranchLT 1 0 4 9,.write 3 8 5,.indexAdd 3 3 2 6,
  .write 3 9 7,.indexAdd 3 3 2 8,.indexAdd 1 1 2 3,.halt]

def ready (s : MachineState) : MachineState :=
  {s with pc:=3,indices:=Function.update (Function.update (Function.update s.indices 1 0) 2 1) 3 (s.indices 16)}

def bodyResult (s : MachineState) : MachineState :=
  {s with
    pc:=3
    indices:=Function.update (Function.update s.indices 3 (s.indices 3+1+1)) 1 (s.indices 1+1)
    memory:=Function.update (Function.update s.memory (s.indices 3) (s.registers 8)) (s.indices 3+1) (s.registers 9)}

theorem fill_length : fillProgram.length=10 := rfl

theorem setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute fillProgram 3 s=some (ready s) := by
  simp [execute,step,fillProgram,ready,hpc]

theorem body_execute (s : MachineState) (hpc : s.pc=3)
    (hGuard : s.indices 1 < s.indices 0) (hOne : s.indices 2=1) :
    execute fillProgram 6 s=some (bodyResult s) := by
  simp [execute,step,fillProgram,bodyResult,hpc,hGuard,hOne]

theorem finish_execute (s : MachineState) (hpc : s.pc=3) (hGuard : ¬s.indices 1 < s.indices 0) :
    execute fillProgram 1 s=some {s with pc:=9} := by
  simp [execute,step,fillProgram,hpc,hGuard]

theorem fill_halted (s : MachineState) (hpc : s.pc=9) : Halted fillProgram s := by
  simp [Halted,fillProgram,hpc]

theorem body_memory_outside (s : MachineState) (x : ℕ)
    (hx : x < s.indices 3 ∨ s.indices 3+2 ≤ x) : (bodyResult s).memory x=s.memory x := by
  simp [bodyResult,Function.update_of_ne (by omega : x≠s.indices 3+1),
    Function.update_of_ne (by omega : x≠s.indices 3)]

theorem body_new_word (s : MachineState) (base n : ℕ) (hCursor : s.indices 3=base+2*n) :
    readComplex (bodyResult s).memory base n=(⟨s.registers 8,s.registers 9⟩:ℂ) := by
  apply Complex.ext <;> simp [bodyResult,readComplex,hCursor,
    Function.update_of_ne (by omega : base+2*n≠base+2*n+1)]

theorem body_index_frame (s : MachineState) (i : ℕ) (hi : 4 ≤ i) :
    (bodyResult s).indices i=s.indices i := by
  simp [bodyResult,Function.update_of_ne (by omega : i≠1),Function.update_of_ne (by omega : i≠3)]

structure Invariant (N base : ℕ) (value : ℂ) (initial : MachineState) (n : ℕ) (s : MachineState) : Prop where
  pc : s.pc=3
  count : s.indices 0=N
  counter : s.indices 1=n
  one : s.indices 2=1
  cursor : s.indices 3=base+2*n
  words : ∀ j < n,readComplex s.memory base j=value
  memory_frame : ∀ x,x < base ∨ base+2*N ≤ x → s.memory x=initial.memory x
  index_frame : ∀ i,4 ≤ i → s.indices i=initial.indices i
  registers : s.registers=initial.registers

theorem invariant_ready (N base : ℕ) (value : ℂ) (s : MachineState)
    (hN : s.indices 0=N) (hBase : s.indices 16=base) : Invariant N base value s 0 (ready s) := by
  refine ⟨rfl,by simp [ready,hN],by simp [ready],by simp [ready],by simp [ready,hBase],?_,
    fun _ _ => rfl,?_,rfl⟩
  · intro j hj;omega
  · intro i hi
    simp [ready,Function.update_of_ne (by omega : i≠1),Function.update_of_ne (by omega : i≠2),
      Function.update_of_ne (by omega : i≠3)]

theorem invariant_step {N base n : ℕ} {value : ℂ} {initial s : MachineState}
    (h : Invariant N base value initial n s) (hn : n < N)
    (hValue : (⟨initial.registers 8,initial.registers 9⟩:ℂ)=value) :
    Invariant N base value initial (n+1) (bodyResult s) := by
  refine ⟨rfl,by simpa [bodyResult] using h.count,by simp [bodyResult,h.counter],
    by simpa [bodyResult] using h.one,?_,?_,?_,?_,h.registers⟩
  · simp [bodyResult,h.cursor]
    omega
  · intro j hj
    by_cases he : j=n
    · subst j
      have hw:=body_new_word s base n h.cursor
      rw [h.registers] at hw
      exact hw.trans hValue
    · have hjn : j < n := by omega
      have hRead : readComplex (bodyResult s).memory base j=readComplex s.memory base j := by
        apply Complex.ext
        · exact body_memory_outside s (base+2*j) (Or.inl (by rw [h.cursor];omega))
        · exact body_memory_outside s (base+2*j+1) (Or.inl (by rw [h.cursor];omega))
      exact hRead.trans (h.words j hjn)
  · intro x hx
    have hOut : x < s.indices 3 ∨ s.indices 3+2 ≤ x := by
      rw [h.cursor]
      rcases hx with hx|hx
      · left;omega
      · right;omega
    exact (body_memory_outside s x hOut).trans (h.memory_frame x hx)
  · intro i hi
    exact (body_index_frame s i hi).trans (h.index_frame i hi)

theorem fillProgram_correct (N base : ℕ) (value : ℂ) (initial : MachineState)
    (hpc : initial.pc=0) (hN : initial.indices 0=N) (hBase : initial.indices 16=base)
    (hValue : (⟨initial.registers 8,initial.registers 9⟩:ℂ)=value) :
    ∃ final,execute fillProgram (6*N+4) initial=some final ∧ Halted fillProgram final ∧ final.pc=9 ∧
      (∀ j < N,readComplex final.memory base j=value) ∧
      (∀ x,x < base ∨ base+2*N ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,4 ≤ i → final.indices i=initial.indices i) ∧ final.registers=initial.registers ∧
      final.indices 0=N ∧ final.indices 16=base ∧ final.indices 1=N ∧ final.indices 3=base+2*N := by
  have hLoop (n : ℕ) (hn : n ≤ N) :
      ∃ s,execute fillProgram (3+6*n) initial=some s ∧ Invariant N base value initial n s := by
    induction n with
    | zero => exact ⟨ready initial,by simpa using setup_execute initial hpc,invariant_ready N base value initial hN hBase⟩
    | succ n ih =>
      obtain ⟨s,hRun,hInv⟩:=ih (by omega)
      have hGuard : s.indices 1 < s.indices 0 := by rw [hInv.counter,hInv.count];omega
      have hBody:=body_execute s hInv.pc hGuard hInv.one
      have hAll : execute fillProgram (3+6*(n+1)) initial=some (bodyResult s) := by
        rw [show 3+6*(n+1)=(3+6*n)+6 by omega,execute_add,hRun,Option.bind_some]
        exact hBody
      exact ⟨bodyResult s,hAll,invariant_step hInv (by omega) hValue⟩
  obtain ⟨s,hRun,hInv⟩:=hLoop N le_rfl
  have hGuard : ¬s.indices 1 < s.indices 0 := by rw [hInv.counter,hInv.count];omega
  have hFinish:=finish_execute s hInv.pc hGuard
  have hAll : execute fillProgram (6*N+4) initial=some {s with pc:=9} := by
    rw [show 6*N+4=(3+6*N)+1 by omega,execute_add,hRun,Option.bind_some]
    exact hFinish
  exact ⟨{s with pc:=9},hAll,fill_halted _ rfl,rfl,hInv.words,hInv.memory_frame,hInv.index_frame,hInv.registers,
    hInv.count,(hInv.index_frame 16 (by decide)).trans hBase,hInv.counter,hInv.cursor⟩

theorem fillProgram_in_caller (before after : Program) (stop : Instruction)
    (N base : ℕ) (value : ℂ) (initial : MachineState) (hpc : initial.pc=before.length)
    (hN : initial.indices 0=N) (hBase : initial.indices 16=base)
    (hValue : (⟨initial.registers 8,initial.registers 9⟩:ℂ)=value) :
    ∃ final,execute (embedProgram before fillProgram after stop) (6*N+4) initial=some final ∧
      (embedProgram before fillProgram after stop)[final.pc]?=some stop ∧ final.pc=before.length+9 ∧
      (∀ j < N,readComplex final.memory base j=value) ∧
      (∀ x,x < base ∨ base+2*N ≤ x → final.memory x=initial.memory x) ∧
      (∀ i,4 ≤ i → final.indices i=initial.indices i) ∧ final.registers=initial.registers := by
  obtain ⟨result,hRun,hHalt,hPc,hWords,hMemory,hIndex,hReal,_,_,_,_⟩:=
    fillProgram_correct N base value {initial with pc:=0} rfl hN hBase hValue
  have hStart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hAll:=embedProgram_execute before fillProgram after stop (6*N+4) {initial with pc:=0} result hRun
  rw [hStart] at hAll
  exact ⟨relocateState before.length result,hAll,embedProgram_halt_target before _ after stop result hHalt,
    congrArg (before.length+·) hPc,hWords,hMemory,hIndex,hReal⟩

end NLAComplexConstantFill
end
