module

public import SpectralRegularisation.Implementation.FastComputedPhaseProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFastComputedPhaseSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastComputedPhaseProgram

def budgetJump (s : MachineState) : MachineState :=
  {s with pc:=15,indices:=Function.update s.indices 40510 0}

theorem budgetJump_execute (k : ℕ) (s : MachineState)
    (hf : (computedProgram k)[s.pc]?=some budgetStop) :
    execute (computedProgram k) 1 s=some (budgetJump s) := by
  simp [execute,step,hf,budgetStop,budgetJump]

def prepared (s : MachineState) : MachineState :=
  let u:=run setupAssignments s
  {u with pc:=24,registers:=Function.update u.registers 44 (u.indices 40518:ℝ)}

theorem setup_execute (k : ℕ) (s : MachineState) (hp : s.pc=15) :
    execute (computedProgram k) 9 s=some (prepared s) := by
  obtain ⟨he,hs⟩:=program_in_caller budgetPrefix (phaseTail k) setupStop setupAssignments s
    (by simpa only [budgetPrefix_length] using hp)
  rw [←as_setup_embed] at he hs
  change execute (computedProgram k) 8 s=some (run setupAssignments s) at he
  change execute (computedProgram k) (8+1) s=some (prepared s)
  rw [execute_add,he,Option.bind_some]
  simp [execute,step,hs,setupStop,prepared]

theorem prepared_fields (K A n : ℕ) (s : MachineState) (hK : s.indices 40300=K)
    (hA : s.indices 17=A) (hn : s.indices 40500=n) (hZero : s.indices 40510=0) :
    (prepared s).indices 40403=2*n ∧ (prepared s).indices 40515=degreeBudget K A ∧
      (prepared s).indices 40519=A ∧
      (prepared s).registers 44=NLAWeightedPhaseTrials.weightedDenominator n (degreeBudget K A) := by
  simp [prepared,run,setupAssignments,applyAssignment,destination,value,hK,hA,hn,hZero,
    degreeBudget,NLAWeightedPhaseTrials.weightedDenominator,Nat.two_mul,Nat.cast_add,Nat.cast_mul,
    Nat.mul_comm,Nat.mul_two,mul_comm,mul_left_comm,mul_assoc]

theorem prepared_memory (s : MachineState) : (prepared s).memory=s.memory := run_memory _ _

theorem prepared_indices (s : MachineState) (i : ℕ)
    (hi : i≠40403 ∧ i≠40511 ∧ i≠40512 ∧ i≠40513 ∧ i≠40514 ∧ i≠40515 ∧ i≠40518 ∧ i≠40519) :
    (prepared s).indices i=s.indices i := by
  change (run setupAssignments s).indices i=s.indices i
  apply run_index_outside
  simp only [setupAssignments,List.mem_cons,List.mem_singleton,destination]
  aesop

theorem prepared_registers (s : MachineState) (i : ℕ) (hi : i≠44) :
    (prepared s).registers i=s.registers i := by
  simp [prepared,hi,run_reals]

end NLAFastComputedPhaseSetup
