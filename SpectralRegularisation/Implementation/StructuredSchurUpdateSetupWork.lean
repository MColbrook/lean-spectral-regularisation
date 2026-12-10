module

public import SpectralRegularisation.Implementation.StructuredSchurUpdateProgramWork

@[expose] public section

noncomputable section
namespace NLAStructuredSchurUpdateSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAStructuredSchurUpdateProgram

theorem Inputs.transfer (d : Data) {s t : MachineState} (h : Inputs d s)
    (hi : ∀ i, 1850 ≤ i → i ≤ 1860 → t.indices i = s.indices i) : Inputs d t :=
  ⟨(hi 1850 (by decide) (by decide)).trans h.n_eq,
   (hi 1851 (by decide) (by decide)).trans h.w_eq,
   (hi 1852 (by decide) (by decide)).trans h.k_eq,
   (hi 1853 (by decide) (by decide)).trans h.b_eq,
   (hi 1854 (by decide) (by decide)).trans h.c_eq,
   (hi 1855 (by decide) (by decide)).trans h.u1_eq,
   (hi 1856 (by decide) (by decide)).trans h.u2_eq,
   (hi 1857 (by decide) (by decide)).trans h.v1_eq,
   (hi 1858 (by decide) (by decide)).trans h.v2_eq,
   (hi 1859 (by decide) (by decide)).trans h.outU_eq,
   (hi 1860 (by decide) (by decide)).trans h.outV_eq⟩

theorem Caches.transfer (d : Data) {s t : MachineState} (h : Caches d s)
    (hi : ∀ i, 1850 ≤ i → i ≤ 1882 → t.indices i = s.indices i) : Caches d t :=
  ⟨Inputs.transfer d h.toInputs (by intro i hlo hhi;exact hi i hlo (by omega)),
   (hi 1870 (by decide) (by decide)).trans h.fresh_eq,
   (hi 1871 (by decide) (by decide)).trans h.cl_eq,
   (hi 1872 (by decide) (by decide)).trans h.r_eq,
   (hi 1873 (by decide) (by decide)).trans h.rb_eq,
   (hi 1874 (by decide) (by decide)).trans h.u_eq,
   (hi 1875 (by decide) (by decide)).trans h.v_eq,
   (hi 1880 (by decide) (by decide)).trans h.zero,
   (hi 1882 (by decide) (by decide)).trans h.words_eq⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem allocation_trace (d : Data) (s : MachineState) (h : Inputs d s) :
    ∃ final, ChainExecution [program allocationArguments] s 29 final ∧ Caches d final ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, 1900 ≤ i → final.indices i = s.indices i) := by
  let final := run allocationArguments {s with pc := 0}
  have hTrace := NLASkinnyDenseSetup.assignment_trace allocationArguments s
  refine ⟨final,hTrace,?_,run_memory _ _,run_reals _ _,?_⟩
  · constructor
    · constructor <;> simp [final,allocationArguments,run,applyAssignment,value,destination,
        h.n_eq,h.w_eq,h.k_eq,h.b_eq,h.c_eq,h.u1_eq,h.u2_eq,h.v1_eq,h.v2_eq,h.outU_eq,h.outV_eq]
    all_goals simp [final,allocationArguments,run,applyAssignment,value,destination,
      h.n_eq,h.w_eq,h.k_eq,h.b_eq,h.c_eq,h.u1_eq,h.u2_eq,h.v1_eq,h.v2_eq,h.outU_eq,h.outV_eq,
      words,freshBase,tempCL,tempR,tempRB,tempU,tempV,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    all_goals ring
  · intro i hi
    apply run_index_outside
    simp [allocationArguments,destination]
    omega

theorem square_sources_before_fresh (d : Data) :
    d.k+2*d.n*d.n ≤ freshBase d ∧ d.b+2*d.n*d.n ≤ freshBase d ∧ d.c+2*d.n*d.n ≤ freshBase d := by
  unfold freshBase
  omega

theorem thin_sources_before_fresh (d : Data) :
    d.u1+words d ≤ freshBase d ∧ d.u2+words d ≤ freshBase d ∧
      d.v1+words d ≤ freshBase d ∧ d.v2+words d ≤ freshBase d ∧
      d.outU+words d ≤ freshBase d ∧ d.outV+words d ≤ freshBase d := by
  unfold freshBase
  omega

theorem temporary_arrays_ordered (d : Data) :
    freshBase d+words d = tempCL d ∧ tempCL d+words d = tempR d ∧
      tempR d+words d = tempRB d ∧ tempRB d+words d = tempU d ∧
      tempU d+words d = tempV d ∧ tempV d+words d = temporaryEnd d := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem arguments_frame (args : List Assignment) (s : MachineState)
    (hDest : ∀ a ∈ args, destination a < 1850) :
    ∀ i, 1850 ≤ i → (run args {s with pc := 0}).indices i = s.indices i := by
  intro i hi
  apply run_index_outside
  intro a ha
  have h := hDest a ha
  omega

end NLAStructuredSchurUpdateSetup
