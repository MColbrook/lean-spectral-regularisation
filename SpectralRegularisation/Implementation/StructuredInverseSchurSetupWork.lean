module

public import SpectralRegularisation.Implementation.StructuredInverseSchurProgramWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseSchurSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseSchurProgram

theorem Inputs.transfer (d : Data) {s t : MachineState} (h : Inputs d s)
    (hi : ∀ i, 4200 ≤ i → i ≤ 4212 → t.indices i = s.indices i) : Inputs d t :=
  ⟨(hi 4200 (by decide) (by decide)).trans h.n_eq,
   (hi 4201 (by decide) (by decide)).trans h.w_eq,
   (hi 4202 (by decide) (by decide)).trans h.k_eq,
   (hi 4203 (by decide) (by decide)).trans h.b_eq,
   (hi 4204 (by decide) (by decide)).trans h.c_eq,
   (hi 4205 (by decide) (by decide)).trans h.lowerRight_eq,
   (hi 4206 (by decide) (by decide)).trans h.u1_eq,
   (hi 4207 (by decide) (by decide)).trans h.u2_eq,
   (hi 4208 (by decide) (by decide)).trans h.v1_eq,
   (hi 4209 (by decide) (by decide)).trans h.v2_eq,
   (hi 4210 (by decide) (by decide)).trans h.leftNodes_eq,
   (hi 4211 (by decide) (by decide)).trans h.rightNodes_eq,
   (hi 4212 (by decide) (by decide)).trans h.base_eq⟩

theorem Caches.transfer (d : Data) {s t : MachineState} (h : Caches d s)
    (hi : ∀ i, 4200 ≤ i → i ≤ 4243 → t.indices i = s.indices i) : Caches d t :=
  ⟨Inputs.transfer d h.toInputs (by intro i hlo hhi;exact hi i hlo (by omega)),
   (hi 4230 (by decide) (by decide)).trans h.leftFactor_eq,
   (hi 4231 (by decide) (by decide)).trans h.rightFactor_eq,
   (hi 4232 (by decide) (by decide)).trans h.schurU_eq,
   (hi 4233 (by decide) (by decide)).trans h.schurV_eq,
   (hi 4234 (by decide) (by decide)).trans h.upperSolve_eq,
   (hi 4235 (by decide) (by decide)).trans h.lowerSolve_eq,
   (hi 4236 (by decide) (by decide)).trans h.correction_eq,
   (hi 4237 (by decide) (by decide)).trans h.schurBase_eq,
   (hi 4240 (by decide) (by decide)).trans h.zero,
   (hi 4242 (by decide) (by decide)).trans h.thin_eq,
   (hi 4243 (by decide) (by decide)).trans h.square_eq⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem allocation_trace (d : Data) (s : MachineState) (h : Inputs d s) :
    ∃ final, ChainExecution [program allocationArguments] s (allocationArguments.length+1) final ∧
      Caches d final ∧ NLAStructuredSchurUpdateProgram.Inputs (liveData d) final ∧
      final.indices 2400 = leftFactor d ∧ final.indices 2401 = rightFactor d ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, 4300 ≤ i → final.indices i = s.indices i) := by
  let final := run allocationArguments {s with pc := 0}
  have he := NLASkinnyDenseSetup.assignment_trace allocationArguments s
  refine ⟨final,he,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · constructor
    · constructor <;> simp [final,allocationArguments,run,applyAssignment,value,destination,
        h.n_eq,h.w_eq,h.k_eq,h.b_eq,h.c_eq,h.lowerRight_eq,h.u1_eq,h.u2_eq,h.v1_eq,h.v2_eq,
        h.leftNodes_eq,h.rightNodes_eq,h.base_eq]
    all_goals simp [final,allocationArguments,run,applyAssignment,value,destination,
      h.n_eq,h.w_eq,h.k_eq,h.b_eq,h.c_eq,h.lowerRight_eq,h.u1_eq,h.u2_eq,h.v1_eq,h.v2_eq,
      h.leftNodes_eq,h.rightNodes_eq,h.base_eq,
      leftFactor,rightFactor,schurU,schurV,upperSolve,lowerSolve,correction,schurBase,thinWords,squareWords,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    all_goals ring
  · constructor <;> simp [final,allocationArguments,run,applyAssignment,value,destination,
      liveData,h.n_eq,h.w_eq,h.k_eq,h.b_eq,h.c_eq,h.lowerRight_eq,h.u1_eq,h.u2_eq,h.v1_eq,h.v2_eq,
      h.leftNodes_eq,h.rightNodes_eq,h.base_eq,
      leftFactor,rightFactor,schurU,schurV,thinWords,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    all_goals ring
  · simp [final,allocationArguments,run,applyAssignment,value,destination,h.base_eq,leftFactor]
  · simp [final,allocationArguments,run,applyAssignment,value,destination,h.base_eq,h.n_eq,h.w_eq,
      leftFactor,rightFactor,thinWords,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  · intro i hi
    apply run_index_outside
    simp [allocationArguments,destination]
    omega

theorem target_order (d : Data) :
    leftFactor d+thinWords d = rightFactor d ∧ rightFactor d+thinWords d = schurU d ∧
      schurU d+thinWords d = schurV d ∧ schurV d+thinWords d = upperSolve d ∧
      upperSolve d+squareWords d = lowerSolve d ∧ lowerSolve d+squareWords d = correction d ∧
      correction d+squareWords d = schurBase d ∧ schurBase d+squareWords d = liveEnd d := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem original_nodes_before_targets (d : Data) (h : Layout d) :
    d.leftNodes+2*d.n ≤ upperSolve d ∧ d.rightNodes+2*d.n ≤ upperSolve d ∧
      d.leftNodes+2*d.n ≤ lowerSolve d ∧ d.rightNodes+2*d.n ≤ lowerSolve d := by
  have hNodes := h.2.2.2.2.2.2.2.2
  simp only [upperSolve,schurV,schurU,rightFactor,leftFactor,lowerSolve] at *
  omega

end NLAStructuredInverseSchurSetup
