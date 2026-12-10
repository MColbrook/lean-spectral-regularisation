module

public import SpectralRegularisation.Implementation.ThinNodeMaterializeProgramWork

@[expose] public section

noncomputable section
namespace NLAThinNodeMaterializeSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAThinNodeMaterializeProgram

theorem Inputs.transfer (d : Data) {s t : MachineState} (h : Inputs d s)
    (hi : ∀ i, 2100 ≤ i → i ≤ 2106 → t.indices i = s.indices i) : Inputs d t := by
  constructor
  · exact (hi 2100 (by decide) (by decide)).trans h.n_eq
  · exact (hi 2101 (by decide) (by decide)).trans h.w_eq
  · exact (hi 2102 (by decide) (by decide)).trans h.u_eq
  · exact (hi 2103 (by decide) (by decide)).trans h.v_eq
  · exact (hi 2104 (by decide) (by decide)).trans h.a_eq
  · exact (hi 2105 (by decide) (by decide)).trans h.b_eq
  · exact (hi 2106 (by decide) (by decide)).trans h.output_eq

theorem Caches.transfer (d : Data) {s t : MachineState} (h : Caches d s)
    (hi : ∀ i, 2100 ≤ i → i ≤ 2141 → t.indices i = s.indices i) : Caches d t := by
  exact ⟨Inputs.transfer d h.toInputs (by intro i hlo hhi;exact hi i hlo (by omega)),
    (hi 2140 (by decide) (by decide)).trans h.fresh_eq,
    (hi 2141 (by decide) (by decide)).trans h.zero⟩

theorem allocation_trace (d : Data) (s : MachineState) (h : Inputs d s) :
    ∃ ready, ChainExecution [program allocationArguments] s 17 ready ∧ Caches d ready ∧
      ready.memory = s.memory ∧ ready.registers = s.registers ∧
      (∀ i, 2150 ≤ i → ready.indices i = s.indices i) := by
  let ready := run allocationArguments {s with pc := 0}
  obtain ⟨he,hh,hpc⟩ := program_correct allocationArguments {s with pc := 0} rfl
  have hInput : Inputs d ready := by
    constructor <;> simp [ready,allocationArguments,run,applyAssignment,value,destination,
      h.n_eq,h.w_eq,h.u_eq,h.v_eq,h.a_eq,h.b_eq,h.output_eq]
  refine ⟨ready,ChainExecution.cons (program allocationArguments) [] s ready ready 16 0 he hh
    (ChainExecution.nil ready),⟨hInput,?_,?_⟩,run_memory _ _,run_reals _ _,?_⟩
  · simp [ready,allocationArguments,run,applyAssignment,value,destination,freshBase,
      h.n_eq,h.w_eq,h.u_eq,h.v_eq,h.a_eq,h.b_eq,h.output_eq,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  · simp [ready,allocationArguments,run,applyAssignment,value,destination]
  · intro i hi
    apply run_index_outside
    simp [allocationArguments,destination]
    omega

theorem original_ends_before_fresh (d : Data) :
    d.u+2*d.n*d.w ≤ freshBase d ∧ d.v+2*d.w*d.n ≤ freshBase d ∧
      d.a+2*d.n ≤ freshBase d ∧ d.b+2*d.n ≤ freshBase d ∧
      d.output+2*d.n*d.n ≤ freshBase d := by
  unfold freshBase
  simp only [Nat.mul_assoc,Nat.mul_comm d.w d.n]
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor <;> omega

end NLAThinNodeMaterializeSetup
