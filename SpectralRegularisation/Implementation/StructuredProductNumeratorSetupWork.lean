module

public import SpectralRegularisation.Implementation.StructuredProductNumeratorProgramWork

@[expose] public section

noncomputable section
namespace NLAStructuredProductNumeratorSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredProductNumeratorProgram

theorem Inputs.transfer (d : Data) {s t : MachineState} (h : Inputs d s)
    (hi : ∀ i, 3000 ≤ i → i ≤ 3008 → t.indices i = s.indices i) : Inputs d t :=
  ⟨(hi 3000 (by decide) (by decide)).trans h.n_eq,
   (hi 3001 (by decide) (by decide)).trans h.w_eq,
   (hi 3002 (by decide) (by decide)).trans h.a_eq,
   (hi 3003 (by decide) (by decide)).trans h.b_eq,
   (hi 3004 (by decide) (by decide)).trans h.ua_eq,
   (hi 3005 (by decide) (by decide)).trans h.va_eq,
   (hi 3006 (by decide) (by decide)).trans h.ub_eq,
   (hi 3007 (by decide) (by decide)).trans h.vb_eq,
   (hi 3008 (by decide) (by decide)).trans h.output_eq⟩

theorem Caches.transfer (d : Data) {s t : MachineState} (h : Caches d s)
    (hi : ∀ i, 3000 ≤ i → i ≤ 3033 → t.indices i = s.indices i) : Caches d t :=
  ⟨Inputs.transfer d h.toInputs (by intro i hlo hhi;exact hi i hlo (by omega)),
   (hi 3020 (by decide) (by decide)).trans h.fresh_eq,
   (hi 3021 (by decide) (by decide)).trans h.aub_eq,
   (hi 3022 (by decide) (by decide)).trans h.first_eq,
   (hi 3023 (by decide) (by decide)).trans h.second_eq,
   (hi 3030 (by decide) (by decide)).trans h.zero,
   (hi 3032 (by decide) (by decide)).trans h.thin_eq,
   (hi 3033 (by decide) (by decide)).trans h.square_eq⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem allocation_trace (d : Data) (s : MachineState) (h : Inputs d s) :
    ∃ final, ChainExecution [program allocationArguments] s (allocationArguments.length+1) final ∧
      Caches d final ∧ final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, 3100 ≤ i → final.indices i = s.indices i) := by
  let final := run allocationArguments {s with pc := 0}
  have he := NLASkinnyDenseSetup.assignment_trace allocationArguments s
  refine ⟨final,he,?_,run_memory _ _,run_reals _ _,?_⟩
  · constructor
    · constructor <;> simp [final,allocationArguments,run,applyAssignment,value,destination,
        h.n_eq,h.w_eq,h.a_eq,h.b_eq,h.ua_eq,h.va_eq,h.ub_eq,h.vb_eq,h.output_eq]
    all_goals simp [final,allocationArguments,run,applyAssignment,value,destination,
      h.n_eq,h.w_eq,h.a_eq,h.b_eq,h.ua_eq,h.va_eq,h.ub_eq,h.vb_eq,h.output_eq,
      thinWords,squareWords,freshBase,aubBase,firstBase,secondBase,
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
      d.output+squareWords d ≤ freshBase d := by
  unfold freshBase
  omega

theorem temporary_order (d : Data) : freshBase d ≤ aubBase d ∧
    aubBase d ≤ firstBase d ∧ firstBase d ≤ secondBase d ∧ secondBase d ≤ temporaryEnd d := by
  simp only [temporaryEnd,secondBase,firstBase,aubBase]
  omega

end NLAStructuredProductNumeratorSetup
