module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.RootDyadicNormPhasesWork
public import SpectralRegularisation.Implementation.RootDyadicNormLoopsWork
public import SpectralRegularisation.Implementation.RootDyadicNormWindowWork

@[expose] public section

/-! Actual raw and embedded positive-scalar norm estimator. The dyadic range
p is never supplied to the program. It only bounds the executed clock.
A vector caller must compute its squared sum and handle zero explicitly. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDyadicNormEstimate
open DeterministicSpectralRegularisation

structure Result (initial final : MachineState) : Prop where
  scale_positive : 0 < final.registers 1
  square : final.registers 2=(final.registers 1)^2
  bounds : initial.registers 0 ≤ final.registers 2 ∧
    final.registers 2 ≤ 4*initial.registers 0
  input_preserved : final.registers 0=initial.registers 0
  indices_preserved : final.indices=initial.indices
  memory_preserved : final.memory=initial.memory
  real_frame : ∀ i, 8 ≤ i → final.registers i=initial.registers i

theorem normProgram_correct (p : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hx : 0 < initial.registers 0)
    (hu : initial.registers 0 ≤ (4:ℝ)^p)
    (hl : 1 ≤ (4:ℝ)^p*initial.registers 0) :
    ∃ ticks final, execute normProgram ticks initial=some final ∧
      Halted normProgram final ∧ final.pc=15 ∧ ticks ≤ 8*p+9 ∧
      Result initial final := by
  obtain ⟨tg,g,hg,htg,hgpos,hgl,hgu⟩ :=
    norm_grow_loop p initial 1 (by norm_num) (by simpa using hu)
  have hcap : g^2 ≤ (4:ℝ)^p*(4*initial.registers 0) := by
    rcases hgu with heq | hsmall
    · rw [heq]
      nlinarith
    · have hpone : (1:ℝ) ≤ (4:ℝ)^p := one_le_pow₀ (by norm_num)
      have hm : 4*initial.registers 0 ≤ (4:ℝ)^p*(4*initial.registers 0) := by
        calc
          _ = 1*(4*initial.registers 0) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hpone (by positivity)
      exact hsmall.le.trans hm
  obtain ⟨ts,d,hs,hts,hd,hdl,hdu⟩ :=
    norm_shrink_loop p initial g hgpos hgl hcap
  refine ⟨7+(tg+ts),atScale initial 15 d,?_,
    (norm_finish initial d hdu).2,rfl,by omega,?_⟩
  · rw [execute_add,norm_setup initial hp]
    change execute normProgram (tg+ts) (atScale initial 7 1)
      =some (atScale initial 15 d)
    rw [execute_add,hg]
    exact hs
  · have hf := atScale_frame initial 15 d
    refine ⟨?_,?_,?_,atScale_input initial 15 d,hf.1,hf.2.1,hf.2.2⟩
    · simpa [atScale] using hd
    · simp [atScale]
    · simpa [atScale] using And.intro hdl hdu

theorem normProgram_terminates (initial : MachineState)
    (hp : initial.pc=0) (hx : 0 < initial.registers 0) :
    ∃ ticks final, execute normProgram ticks initial=some final ∧
      Halted normProgram final ∧ final.pc=15 ∧ Result initial final := by
  obtain ⟨p,hu,hl⟩ := exists_dyadic_window (initial.registers 0) hx
  obtain ⟨ticks,final,he,hh,hpc,ht,hr⟩ :=
    normProgram_correct p initial hp hx hu hl
  exact ⟨ticks,final,he,hh,hpc,hr⟩

theorem normProgram_in_caller (before after : Program) (stop : Instruction)
    (p : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (hx : 0 < s.registers 0) (hu : s.registers 0 ≤ (4:ℝ)^p)
    (hl : 1 ≤ (4:ℝ)^p*s.registers 0) :
    ∃ ticks final,
      execute (embedProgram before normProgram after stop) ticks s=some final ∧
      (embedProgram before normProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+15 ∧ ticks ≤ 8*p+9 ∧ Result s final := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨ticks,f,he,hh,hpc,ht,hr⟩ :=
    normProgram_correct p initial rfl hx hu hl
  have hs : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hec := embedProgram_execute before normProgram after stop ticks initial f he
  rw [hs] at hec
  refine ⟨ticks,relocateState before.length f,hec,
    embedProgram_halt_target before normProgram after stop f hh,
    congrArg (before.length+·) hpc,ht,?_⟩
  exact ⟨hr.scale_positive,hr.square,hr.bounds,hr.input_preserved,
    hr.indices_preserved,hr.memory_preserved,hr.real_frame⟩

end NLARootDyadicNormEstimate
end
