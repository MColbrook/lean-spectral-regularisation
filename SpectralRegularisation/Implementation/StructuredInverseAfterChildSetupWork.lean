module

public import SpectralRegularisation.Implementation.StructuredInverseAfterChildProgramWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseAfterChildSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseAfterChildProgram

theorem Inputs.transfer (d : Data) {s t : MachineState} (h : Inputs d s)
    (hi : ∀ i, 4600 ≤ i → i ≤ 4614 → t.indices i = s.indices i) : Inputs d t :=
  ⟨(hi 4600 (by decide) (by decide)).trans h.n_eq,(hi 4601 (by decide) (by decide)).trans h.w_eq,
   (hi 4602 (by decide) (by decide)).trans h.k_eq,(hi 4603 (by decide) (by decide)).trans h.t_eq,
   (hi 4604 (by decide) (by decide)).trans h.p_eq,(hi 4605 (by decide) (by decide)).trans h.q_eq,
   (hi 4606 (by decide) (by decide)).trans h.lu_eq,(hi 4607 (by decide) (by decide)).trans h.rv_eq,
   (hi 4608 (by decide) (by decide)).trans h.us_eq,(hi 4609 (by decide) (by decide)).trans h.vs_eq,
   (hi 4610 (by decide) (by decide)).trans h.schur_eq,(hi 4611 (by decide) (by decide)).trans h.leftNodes_eq,
   (hi 4612 (by decide) (by decide)).trans h.rightNodes_eq,(hi 4613 (by decide) (by decide)).trans h.base_eq,
   (hi 4614 (by decide) (by decide)).trans h.output_eq⟩

theorem Caches.transfer (d : Data) {s t : MachineState} (h : Caches d s)
    (hi : ∀ i, 4600 ≤ i → i ≤ 4625 → t.indices i = s.indices i) : Caches d t :=
  ⟨Inputs.transfer d h.toInputs (by intro i hlo hhi;exact hi i hlo (by omega)),
    (hi 4620 (by decide) (by decide)).trans h.zero,(hi 4622 (by decide) (by decide)).trans h.words_eq,
    (hi 4623 (by decide) (by decide)).trans h.zeroBase_eq,(hi 4624 (by decide) (by decide)).trans h.negative_eq,
    (hi 4625 (by decide) (by decide)).trans h.synthetic_eq⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem allocation_trace (d : Data) (s : MachineState) (h : Inputs d s) :
    ∃ final, ChainExecution [program allocationArguments] s (allocationArguments.length+1) final ∧
      Caches d final ∧ NLAStructuredInverseSchurProgram.Inputs (syntheticData d) final ∧
      final.indices 0 = squareWords d ∧ final.indices 16 = zeroBase d ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, 4700 ≤ i → final.indices i = s.indices i) := by
  let final := run allocationArguments {s with pc := 0}
  have he := NLASkinnyDenseSetup.assignment_trace allocationArguments s
  have hi (i : ℕ) (hI : 4700 ≤ i) : final.indices i = s.indices i := by
    apply run_index_outside
    simp [allocationArguments,destination]
    omega
  refine ⟨final,he,?_,?_,?_,?_,run_memory _ _,run_reals _ _,hi⟩
  · constructor
    · apply Inputs.transfer d h
      intro i hlo hhi
      apply run_index_outside
      simp [allocationArguments,destination]
      omega
    all_goals simp [final,allocationArguments,run,applyAssignment,value,destination,
      h.n_eq,h.base_eq,squareWords,zeroBase,negativeBase,syntheticBase,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  · constructor <;> simp [final,allocationArguments,run,applyAssignment,value,destination,syntheticData,
      h.n_eq,h.w_eq,h.t_eq,h.q_eq,h.p_eq,h.us_eq,h.lu_eq,h.vs_eq,h.rv_eq,h.rightNodes_eq,h.leftNodes_eq,h.base_eq,
      squareWords,negativeBase,syntheticBase,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  · simp [final,allocationArguments,run,applyAssignment,value,destination,h.n_eq,squareWords,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  · simp [final,allocationArguments,run,applyAssignment,value,destination,h.base_eq,zeroBase]

theorem synthetic_layout (d : Data) (h : Layout d) : NLAStructuredInverseSchurProgram.Layout (syntheticData d) := by
  have hT := h (d.t,squareWords d) (by simp [rawSpans])
  have hP := h (d.p,squareWords d) (by simp [rawSpans])
  have hQ := h (d.q,squareWords d) (by simp [rawSpans])
  have hUS := h (d.us,thinWords d) (by simp [rawSpans])
  have hLU := h (d.lu,thinWords d) (by simp [rawSpans])
  have hVS := h (d.vs,thinWords d) (by simp [rawSpans])
  have hRV := h (d.rv,thinWords d) (by simp [rawSpans])
  have hLN := h (d.leftNodes,2*d.n) (by simp [rawSpans])
  have hRN := h (d.rightNodes,2*d.n) (by simp [rawSpans])
  dsimp [NLAStructuredInverseSchurProgram.Layout,syntheticData,
    NLAStructuredInverseSchurProgram.squareWords,NLAStructuredInverseSchurProgram.thinWords,
    syntheticBase,negativeBase,squareWords,thinWords] at *
  omega

end NLAStructuredInverseAfterChildSetup
