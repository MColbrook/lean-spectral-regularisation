module

public import SpectralRegularisation.Implementation.StoredStructuredProductProgramWork

@[expose] public section

noncomputable section
namespace NLAStoredStructuredProductSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStoredStructuredProductProgram

theorem Inputs.transfer (d : Data) {s t : MachineState} (h : Inputs d s)
    (hi : ∀ i, 3500 ≤ i → i ≤ 3510 → t.indices i = s.indices i) : Inputs d t :=
  ⟨(hi 3500 (by decide) (by decide)).trans h.n_eq,
   (hi 3501 (by decide) (by decide)).trans h.w_eq,
   (hi 3502 (by decide) (by decide)).trans h.a_eq,
   (hi 3503 (by decide) (by decide)).trans h.b_eq,
   (hi 3504 (by decide) (by decide)).trans h.ua_eq,
   (hi 3505 (by decide) (by decide)).trans h.va_eq,
   (hi 3506 (by decide) (by decide)).trans h.ub_eq,
   (hi 3507 (by decide) (by decide)).trans h.vb_eq,
   (hi 3508 (by decide) (by decide)).trans h.nodeA_eq,
   (hi 3509 (by decide) (by decide)).trans h.nodeC_eq,
   (hi 3510 (by decide) (by decide)).trans h.output_eq⟩

theorem Caches.transfer (d : Data) {s t : MachineState} (h : Caches d s)
    (hi : ∀ i, 3500 ≤ i → i ≤ 3591 → t.indices i = s.indices i) : Caches d t :=
  ⟨Inputs.transfer d h.toInputs (by intro i hlo hhi;exact hi i hlo (by omega)),
   (hi 3580 (by decide) (by decide)).trans h.zero,
   (hi 3590 (by decide) (by decide)).trans h.fresh_eq,
   (hi 3591 (by decide) (by decide)).trans h.diagonal_eq⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem allocation_trace (d : Data) (s : MachineState) (h : Inputs d s) :
    ∃ final, ChainExecution [program allocationArguments] s (allocationArguments.length+1) final ∧
      Caches d final ∧ NLAStructuredProductNumeratorProgram.Inputs (numeratorData d) final ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, 3600 ≤ i → final.indices i = s.indices i) := by
  let final := run allocationArguments {s with pc := 0}
  have he := NLASkinnyDenseSetup.assignment_trace allocationArguments s
  refine ⟨final,he,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · constructor
    · constructor <;> simp [final,allocationArguments,run,applyAssignment,value,destination,
        h.n_eq,h.w_eq,h.a_eq,h.b_eq,h.ua_eq,h.va_eq,h.ub_eq,h.vb_eq,h.nodeA_eq,h.nodeC_eq,h.output_eq]
    all_goals simp [final,allocationArguments,run,applyAssignment,value,destination,
      h.n_eq,h.w_eq,h.a_eq,h.b_eq,h.ua_eq,h.va_eq,h.ub_eq,h.vb_eq,h.nodeA_eq,h.nodeC_eq,h.output_eq,
      freshBase,thinWords,squareWords,diagonalBase,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    all_goals ring
  · constructor <;> simp [final,allocationArguments,run,applyAssignment,value,destination,
      h.n_eq,h.w_eq,h.a_eq,h.b_eq,h.ua_eq,h.va_eq,h.ub_eq,h.vb_eq,h.nodeA_eq,h.nodeC_eq,h.output_eq,
      numeratorData,freshBase,thinWords,squareWords,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    all_goals ring
  · intro i hi
    apply run_index_outside
    simp [allocationArguments,destination]
    omega

theorem original_ends_before_fresh (d : Data) :
    d.a+squareWords d ≤ freshBase d ∧ d.b+squareWords d ≤ freshBase d ∧
      d.ua+thinWords d ≤ freshBase d ∧ d.va+thinWords d ≤ freshBase d ∧
      d.ub+thinWords d ≤ freshBase d ∧ d.vb+thinWords d ≤ freshBase d ∧
      d.nodeA+2*d.n ≤ freshBase d ∧ d.nodeC+2*d.n ≤ freshBase d ∧
      d.output+squareWords d ≤ freshBase d := by
  unfold freshBase
  omega

end NLAStoredStructuredProductSetup
