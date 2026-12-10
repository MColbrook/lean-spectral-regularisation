module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.RootReciprocalSqrtPhasesWork
public import SpectralRegularisation.Implementation.RootReciprocalSqrtInvariantWork
public import SpectralRegularisation.Implementation.RootReciprocalSqrtIterationWork
public import SpectralRegularisation.Implementation.RootReciprocalSqrtPrecisionWork

@[expose] public section

/-! Raw and embedded execution of the counted Newton refinement.
The raw k-step program is correct for all real inputs. Accuracy additionally
uses the calibrated norm window and the explicit relation 4*bits <= 2^k.
Computing k from the caller's bits is a separate program obligation. -/
noncomputable section
set_option autoImplicit false
namespace NLARootReciprocalSqrt
open DeterministicSpectralRegularisation

structure Result (k : ℕ) (initial final : MachineState) : Prop where
  count_eq : final.indices 84000=k
  counter_eq : final.indices 84001=k
  one_eq : final.indices 84002=1
  input_eq : final.registers 0=initial.registers 0
  value_eq : final.registers 1=iterate (initial.registers 0) (initial.registers 1) k
  memory_eq : final.memory=initial.memory
  index_frame : ∀ i, i≠84001 → i≠84002 → final.indices i=initial.indices i
  real_frame : ∀ i, 6 ≤ i → final.registers i=initial.registers i

theorem newtonProgram_correct (k : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hk : initial.indices 84000=k) :
    ∃ final, execute newtonProgram (8*k+5) initial=some final ∧
      Halted newtonProgram final ∧ final.pc=12 ∧ Result k initial final := by
  obtain ⟨s,he,hv⟩ := newton_iterations k k initial hp hk le_rfl
  have hguard : s.indices 84000 ≤ s.indices 84001 := by
    rw [hv.count_eq,hv.counter_eq]
  have hexit := newton_exit s hv.pc_eq hguard
  refine ⟨{s with pc:=12},?_,hexit.2,rfl,?_⟩
  · rw [show 8*k+5=(4+8*k)+1 by omega,execute_add,he]
    exact hexit.1
  · exact ⟨hv.count_eq,hv.counter_eq,hv.one_eq,hv.input_eq,hv.value_eq,
      hv.memory_eq,hv.index_frame,hv.real_frame⟩

theorem newtonProgram_accuracy (k bits : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hk : initial.indices 84000=k)
    (d : ℝ) (hd : 0 < d)
    (hupper : initial.registers 0 ≤ d^2) (hlower : d^2 ≤ 4*initial.registers 0)
    (hy : initial.registers 1=d⁻¹) (hcount : 4*bits ≤ 2^k) :
    ∃ final, execute newtonProgram (8*k+5) initial=some final ∧
      Halted newtonProgram final ∧ final.pc=12 ∧ Result k initial final ∧
      0 < final.registers 1 ∧ 0 ≤ residual (initial.registers 0) (final.registers 1) ∧
      residual (initial.registers 0) (final.registers 1) ≤ (1/2:ℝ)^bits := by
  obtain ⟨final,he,hh,hpc,hr⟩ := newtonProgram_correct k initial hp hk
  refine ⟨final,he,hh,hpc,hr,?_,?_⟩
  · rw [hr.value_eq,hy]
    exact (calibrated_iterate (initial.registers 0) d hd hupper hlower k).1
  · rw [hr.value_eq,hy]
    exact calibrated_precision (initial.registers 0) d hd hupper hlower bits k hcount

theorem newtonProgram_in_caller (before after : Program) (stop : Instruction)
    (k : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (hk : s.indices 84000=k) :
    ∃ final, execute (embedProgram before newtonProgram after stop) (8*k+5) s=some final ∧
      (embedProgram before newtonProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+12 ∧ Result k s final := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨f,he,hh,hpc,hr⟩ := newtonProgram_correct k initial rfl hk
  have hs : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hec := embedProgram_execute before newtonProgram after stop (8*k+5) initial f he
  rw [hs] at hec
  refine ⟨relocateState before.length f,hec,
    embedProgram_halt_target before newtonProgram after stop f hh,
    congrArg (before.length+·) hpc,?_⟩
  exact ⟨hr.count_eq,hr.counter_eq,hr.one_eq,hr.input_eq,hr.value_eq,
    hr.memory_eq,hr.index_frame,hr.real_frame⟩

end NLARootReciprocalSqrt
end
