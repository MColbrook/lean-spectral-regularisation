module

public import SpectralRegularisation.Implementation.RootPositiveSquareBisectionLoopWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootPositiveSquareBisectionProgram
open DeterministicSpectralRegularisation NLARootPositiveSquareBisection

structure Output (q : ℝ) (bits : ℕ) (initial final : MachineState) : Prop where
  argument : final.registers 0=q
  bitsArg : final.indices 0=bits
  counter : final.indices 1=bits
  lower : final.registers 1=(bounds q bits).1
  upper : final.registers 2=(bounds q bits).2
  memory : final.memory=initial.memory
  indices : ∀ i,3 ≤ i → final.indices i=initial.indices i
  reals : ∀ i,6 ≤ i → final.registers i=initial.registers i

theorem bisectionProgram_correct (s : MachineState) (hpc : s.pc=0) :
    ∃ f,execute bisectionProgram (7*s.indices 0+6) s=some f ∧
      Halted bisectionProgram f ∧ Output (s.registers 0) (s.indices 0) s f := by
  let u:=initialized s
  have hInit:=initialize_execute s hpc
  obtain ⟨f,he,hh,hb,hc,hq,hl,hu,hm,hn,hre⟩:=remaining_loop
    (s.registers 0) (s.indices 0) 0 u rfl
    (by simp [u,initialized]) (by simp [u,initialized])
    (by simp [u,initialized]) (by simp [u,initialized])
    (by simp [u,initialized]) (by simp [u,initialized,bounds]) (by simp [u,initialized,bounds])
  have hRun : execute bisectionProgram (5+(7*s.indices 0+1)) s=some f := by
    rw [execute_add,hInit]
    exact he
  refine ⟨f,?_,hh,?_⟩
  · rw [show 7*s.indices 0+6=5+(7*s.indices 0+1) by omega]
    exact hRun
  · refine ⟨hq,?_,?_,?_,?_,hm,?_,?_⟩
    · simpa using hb
    · simpa using hc
    · simpa using hl
    · simpa using hu
    · intro i hi
      exact (hn i hi).trans (by simp [u,initialized,show i ≠ 1 by omega,show i ≠ 2 by omega])
    · intro i hi
      exact (hre i hi).trans (by simp [u,initialized,show i ≠ 1 by omega,show i ≠ 2 by omega,show i ≠ 3 by omega])

theorem bisectionProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc=before.length) :
    ∃ f,execute (embedProgram before bisectionProgram after stop) (7*s.indices 0+6) s=some f ∧
      (embedProgram before bisectionProgram after stop)[f.pc]?=some stop ∧
      Output (s.registers 0) (s.indices 0) s f := by
  obtain ⟨f,hr,hh,hout⟩:=bisectionProgram_correct {s with pc:=0} rfl
  have he:=embedProgram_execute before bisectionProgram after stop (7*s.indices 0+6) {s with pc:=0} f hr
  have hEntry : relocateState before.length {s with pc:=0}=s := by
    cases s; simp_all [relocateState]
  rw [hEntry] at he
  refine ⟨relocateState before.length f,he,
    embedProgram_halt_target before bisectionProgram after stop f hh,?_⟩
  exact ⟨hout.argument,hout.bitsArg,hout.counter,hout.lower,hout.upper,
    hout.memory,hout.indices,hout.reals⟩

theorem Output.quality {q : ℝ} {bits : ℕ} {s f : MachineState} (h : Output q bits s f)
    (hOne : 1 ≤ q) (hFour : q ≤ 4) :
    0 ≤ f.registers 1 ∧ f.registers 1 ≤ f.registers 2 ∧
    (f.registers 1)^2 ≤ q ∧ q ≤ (f.registers 2)^2 ∧
    f.registers 2-f.registers 1=2*(1/2)^bits ∧
    1 ≤ f.registers 2 ∧ (f.registers 2)^2 ≤ (1+2*(1/2)^bits)^2*q := by
  simp only [h.lower,h.upper]
  obtain ⟨hlo,horder,hl,hu⟩:=bounds_valid q hOne hFour bits
  exact ⟨hlo,horder,hl,hu,bounds_width q bits,bounds_upper_ge_one q hOne hFour bits,
    bounds_relative_square q hOne hFour bits⟩

end NLARootPositiveSquareBisectionProgram
end
