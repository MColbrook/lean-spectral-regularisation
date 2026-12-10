module

public import SpectralRegularisation.Implementation.StructuredInverseBlockJoinProgramWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseBlockJoinSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseBlockJoinProgram NLAPositiveInverseOperations NLAPositiveInverseLayout

theorem Inputs.transfer (d : Data) {s t : MachineState} (h : Inputs d s)
    (hi : ∀ i, 4500 ≤ i → i ≤ 4507 → t.indices i = s.indices i) : Inputs d t :=
  ⟨(hi 4500 (by decide) (by decide)).trans h.n_eq,
   (hi 4501 (by decide) (by decide)).trans h.k_eq,
   (hi 4502 (by decide) (by decide)).trans h.correction_eq,
   (hi 4503 (by decide) (by decide)).trans h.upper_eq,
   (hi 4504 (by decide) (by decide)).trans h.lower_eq,
   (hi 4505 (by decide) (by decide)).trans h.childInverse_eq,
   (hi 4506 (by decide) (by decide)).trans h.scratch_eq,
   (hi 4507 (by decide) (by decide)).trans h.output_eq⟩

theorem controls_trace (d : Data) (s : MachineState) (h : Inputs d s) :
    ∃ final, ChainExecution [program controlsArguments] s 11 final ∧
      Controls (d.n+d.n) d.n 0 d.scratch 0 0 final ∧ Inputs d final ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, 4500 ≤ i → final.indices i = s.indices i) := by
  let final := run controlsArguments {s with pc := 0}
  have he := NLASkinnyDenseSetup.assignment_trace controlsArguments s
  have hi (i : ℕ) (hI : 4500 ≤ i) : final.indices i = s.indices i := by
    apply run_index_outside
    simp [controlsArguments,destination]
    omega
  refine ⟨final,he,?_,Inputs.transfer d h (by intro i hlo hhi;exact hi i hlo),
    run_memory _ _,run_reals _ _,hi⟩
  constructor <;> simp [final,controlsArguments,run,applyAssignment,value,destination,h.n_eq,h.scratch_eq,
    Nat.two_mul,Nat.mul_two]

theorem copy_arguments_values (n base sourceIndex offset : ℕ) (s : MachineState)
    (h : Controls (n+n) n 0 base 0 0 s) (hSourceIndex : 4500 ≤ sourceIndex) :
    (run (copyArguments sourceIndex offset) {s with pc := 0}).indices 0 = 2*n*n ∧
      (run (copyArguments sourceIndex offset) {s with pc := 0}).indices 15 = s.indices sourceIndex ∧
      (run (copyArguments sourceIndex offset) {s with pc := 0}).indices 16 = slot base (n+n) offset := by
  have h0 : sourceIndex ≠ 0 := by omega
  have h15 : sourceIndex ≠ 15 := by omega
  simp [copyArguments,NLAUniformPositiveInverseProgram.slotAssignments,run,applyAssignment,value,destination,
    h.child,h.two,h.zero,h.base,h.square,slot,h0,h15,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem copy_arguments_frame (sourceIndex offset : ℕ) (s : MachineState) (i : ℕ)
    (hi : 1063 ≤ i) (hs : i ≠ 1072) :
    (run (copyArguments sourceIndex offset) {s with pc := 0}).indices i = s.indices i := by
  apply run_index_outside
  simp [copyArguments,NLAUniformPositiveInverseProgram.slotAssignments,destination]
  omega

end NLAStructuredInverseBlockJoinSetup
