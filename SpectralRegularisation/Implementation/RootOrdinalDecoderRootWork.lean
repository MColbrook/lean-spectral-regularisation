module

public import SpectralRegularisation.Implementation.RootOrdinalDecoderPhasesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootOrdinalDecoder
open DeterministicSpectralRegularisation

structure Valid (q j : ℕ) (initial s : MachineState) : Prop where
  pc : s.pc=2
  counter : s.indices 1=j
  one : s.indices 2=1
  scalar : s.registers 0=(q:ℝ)
  memory : s.memory=initial.memory
  indexFrame : ∀i,i≠1 → i≠2 → s.indices i=initial.indices i
  realFrame : ∀r,r≠1 → s.registers r=initial.registers r

theorem ready_valid (q : ℕ) (s : MachineState) (hValue : s.registers 0=(q:ℝ)) :
    Valid q 0 s (ready s) := by
  constructor
  · rfl
  · simp [ready]
  · simp [ready]
  · exact hValue
  · rfl
  · intro i h1 h2
    simp [ready,h1,h2]
  · intro r hr
    rfl

theorem advanced_valid {q j : ℕ} {initial s : MachineState}
    (h : Valid q j initial s) : Valid q (j+1) initial (advanced s) := by
  constructor
  · rfl
  · simp [advanced,readCounter,h.counter,h.one]
  · simpa [advanced,readCounter] using h.one
  · simpa [advanced,readCounter] using h.scalar
  · exact h.memory
  · intro i h1 h2
    change (Function.update s.indices 1 (s.indices 1+s.indices 2)) i=initial.indices i
    rw [Function.update_of_ne h1]
    exact h.indexFrame i h1 h2
  · intro r hr
    change (Function.update s.registers 1 (s.indices 1:ℝ)) r=initial.registers r
    rw [Function.update_of_ne hr]
    exact h.realFrame r hr

theorem iterations (q : ℕ) (initial : MachineState) (hp : initial.pc=0)
    (hValue : initial.registers 0=(q:ℝ)) (j : ℕ) :
    j ≤ q → ∃s,execute ordinalProgram (2+3*j) initial=some s ∧ Valid q j initial s := by
  induction j with
  | zero =>
    intro hj
    exact ⟨ready initial,by simpa using setup_execute initial hp,ready_valid q initial hValue⟩
  | succ j ih =>
    intro hj
    obtain ⟨s,he,hs⟩:=ih (by omega)
    have hlt : (s.indices 1:ℝ) < s.registers 0 := by
      rw [hs.counter,hs.scalar]
      exact_mod_cast (show j < q by omega)
    refine ⟨advanced s,?_,advanced_valid hs⟩
    rw [show 2+3*(j+1)=(2+3*j)+3 by omega,execute_add,he,Option.bind_some]
    exact body_execute s hs.pc hlt

theorem ordinalProgram_correct (q : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hValue : initial.registers 0=(q:ℝ)) :
    ∃f,execute ordinalProgram (3*q+4) initial=some f ∧ Halted ordinalProgram f ∧
      f.pc=5 ∧ f.indices 1=q ∧ f.indices 2=1 ∧ f.registers 1=(q:ℝ) ∧
      f.memory=initial.memory ∧
      (∀i,i≠1 → i≠2 → f.indices i=initial.indices i) ∧
      (∀r,r≠1 → f.registers r=initial.registers r) := by
  obtain ⟨s,he,hs⟩:=iterations q initial hp hValue q le_rfl
  obtain ⟨hf,hh⟩:=finish_execute s hs.pc (by rw [hs.counter,hs.scalar])
  refine ⟨{readCounter s with pc:=5},?_,hh,rfl,hs.counter,hs.one,?_,hs.memory,hs.indexFrame,?_⟩
  · rw [show 3*q+4=(2+3*q)+2 by omega,execute_add,he,Option.bind_some]
    exact hf
  · simp [readCounter,hs.counter]
  · intro r hr
    change (Function.update s.registers 1 (s.indices 1:ℝ)) r=initial.registers r
    rw [Function.update_of_ne hr]
    exact hs.realFrame r hr

theorem ordinalProgram_in_caller (before after : Program) (stop : Instruction)
    (q : ℕ) (s : MachineState) (hp : s.pc=before.length) (hValue : s.registers 0=(q:ℝ)) :
    ∃f,execute (embedProgram before ordinalProgram after stop) (3*q+4) s=some f ∧
      (embedProgram before ordinalProgram after stop)[f.pc]?=some stop ∧
      f.pc=before.length+5 ∧ f.indices 1=q ∧ f.indices 2=1 ∧ f.registers 1=(q:ℝ) ∧
      f.memory=s.memory ∧
      (∀i,i≠1 → i≠2 → f.indices i=s.indices i) ∧
      (∀r,r≠1 → f.registers r=s.registers r) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨f,he,hh,hpc,hq,hone,hreal,hm,hn,hr⟩:=ordinalProgram_correct q initial rfl hValue
  have hs : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hec:=embedProgram_execute before ordinalProgram after stop (3*q+4) initial f he
  rw [hs] at hec
  exact ⟨relocateState before.length f,hec,
    embedProgram_halt_target before ordinalProgram after stop f hh,
    congrArg (before.length+·) hpc,hq,hone,hreal,hm,hn,hr⟩

end NLARootOrdinalDecoder
end
