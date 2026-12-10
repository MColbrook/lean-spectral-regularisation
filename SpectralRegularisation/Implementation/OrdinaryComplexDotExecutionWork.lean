module

public import SpectralRegularisation.Implementation.OrdinaryComplexDotInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAOrdinaryComplexDotExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAOrdinaryComplexDotProgram NLAOrdinaryComplexDotInvariant

theorem loop_execute (initial : MachineState) (remaining : ℕ) :
    ∀j s, j+remaining=initial.indices 0 → Valid initial j s →
    ∃final, execute dotProgram (18*remaining) s=some final ∧
      Valid initial (j+remaining) final := by
  induction remaining with
  | zero =>
    intro j s hj hs
    exact ⟨s,rfl,by simpa using hs⟩
  | succ remaining ih =>
    intro j s hj hs
    have hlt : s.indices 2<s.indices 0 := by
      rw [hs.counter_eq,hs.count_eq]
      omega
    have hb:=body_execute s hs.pc_eq hlt
    have hv:=body_valid initial s j hs
    obtain ⟨final,he,hf⟩:=ih (j+1) (bodyResult s) (by omega) hv
    refine ⟨final,?_,?_⟩
    · rw [show 18*(remaining+1)=18+18*remaining by omega,
        execute_add,hb,Option.bind_some]
      exact he
    · convert hf using 1 <;> omega

theorem stored_value (initial s : MachineState) (j : ℕ) (h : Valid initial j s) :
    readComplex (stored s).memory (initial.indices 17) 0=prefixValue initial j := by
  have ho:=h.indices_high 17 (by decide)
  apply Complex.ext <;>
    simp [stored,readComplex,ho,h.one_eq,h.sum_re,h.sum_im]

theorem stored_memory (initial s : MachineState) (j : ℕ) (h : Valid initial j s) :
    ∀x, x < initial.indices 17 ∨ initial.indices 17+2≤x →
      (stored s).memory x=initial.memory x := by
  have ho:=h.indices_high 17 (by decide)
  intro x hx
  simp [stored,ho,h.one_eq,h.memory_eq,
    Function.update_of_ne (by omega : x≠initial.indices 17),
    Function.update_of_ne (by omega : x≠initial.indices 17+1)]

theorem dotProgram_correct (s : MachineState) (hp : s.pc=0) :
    ∃final, execute dotProgram (18*s.indices 0+12) s=some final ∧
      Halted dotProgram final ∧ final.pc=29 ∧
      readComplex final.memory (s.indices 17) 0=prefixValue s (s.indices 0) ∧
      (∀x, x < s.indices 17 ∨ s.indices 17+2≤x → final.memory x=s.memory x) ∧
      (∀r,11≤r → final.indices r=s.indices r) ∧
      (∀r,8≤r → final.registers r=s.registers r) := by
  obtain ⟨last,he,hv⟩:=loop_execute s (s.indices 0) 0 (initialized s)
    (by omega) (initialized_valid s)
  have hl : Valid s (s.indices 0) last := by simpa using hv
  have hf:=finish_execute last hl.pc_eq (by rw [hl.count_eq,hl.counter_eq])
  refine ⟨stored last,?_,halt_fetch,rfl,stored_value s last _ hl,
    stored_memory s last _ hl,?_,?_⟩
  · rw [show 18*s.indices 0+12=8+(18*s.indices 0+4) by omega,
      execute_add,initialize_execute s hp,Option.bind_some,
      execute_add,he,Option.bind_some]
    exact hf
  · intro r hr
    simp [stored,Function.update_of_ne (by omega : r≠10),hl.indices_high r hr]
  · exact hl.registers_high

theorem dotProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hp : s.pc=before.length) :
    ∃final, execute (embedProgram before dotProgram after stop)
        (18*s.indices 0+12) s=some final ∧
      (embedProgram before dotProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+29 ∧
      readComplex final.memory (s.indices 17) 0=prefixValue s (s.indices 0) ∧
      (∀x, x < s.indices 17 ∨ s.indices 17+2≤x → final.memory x=s.memory x) ∧
      (∀r,11≤r → final.indices r=s.indices r) ∧
      (∀r,8≤r → final.registers r=s.registers r) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨final,he,hh,hpc,hw,hm,hi,hr⟩:=dotProgram_correct initial rfl
  have hs : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have ht:=embedProgram_execute before dotProgram after stop
    (18*s.indices 0+12) initial final he
  rw [hs] at ht
  exact ⟨relocateState before.length final,ht,
    embedProgram_halt_target before dotProgram after stop final hh,
    congrArg (before.length+·) hpc,hw,hm,hi,hr⟩

end NLAOrdinaryComplexDotExecution
