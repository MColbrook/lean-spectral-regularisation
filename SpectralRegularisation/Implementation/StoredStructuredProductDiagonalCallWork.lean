module

public import SpectralRegularisation.Implementation.StoredStructuredProductSetupWork

@[expose] public section

noncomputable section
namespace NLAStoredStructuredProductDiagonalCall
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStoredStructuredProductProgram NLAStoredStructuredProductSetup

theorem diagonal_call (d : Data) (s : MachineState) (h : Caches d s) :
    ∃ ticks final, ChainExecution [program diagonalArguments,NLADiagonalProductProgram.diagonalProgram] s ticks final ∧
      ticks ≤ (18*d.n*d.n+15*d.n+6)+6 ∧
      (∀ i : Fin d.n, NLAComplexScalarProduct.complexWord final.memory (diagonalBase d+2*i.val) =
        (readRect s.memory d.a d.n d.n*readRect s.memory d.b d.n d.n) i i) ∧
      Caches d final ∧
      (∀ x, x < diagonalBase d ∨ diagonalBase d+2*d.n ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 3500 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  let ready := run diagonalArguments {s with pc := 0}
  have hArgs : ready.indices 2000 = d.n ∧ ready.indices 2001 = d.a ∧
      ready.indices 2002 = d.b ∧ ready.indices 2003 = diagonalBase d := by
    simp [ready,diagonalArguments,run,applyAssignment,value,destination,
      h.n_eq,h.a_eq,h.b_eq,h.diagonal_eq,h.zero]
  have hArgsFrame (i : ℕ) (hi : 3500 ≤ i) : ready.indices i = s.indices i := by
    apply run_index_outside
    simp [diagonalArguments,destination]
    omega
  have hA : d.a+2*d.n*d.n ≤ diagonalBase d := by
    have hEnd := (original_ends_before_fresh d).1
    simp only [squareWords,diagonalBase] at *
    omega
  have hB : d.b+2*d.n*d.n ≤ diagonalBase d := by
    have hEnd := (original_ends_before_fresh d).2.1
    simp only [squareWords,diagonalBase] at *
    omega
  obtain ⟨t,final,he,hh,hpc,ht,hValue,hm,hn,ha,hb,ho,hi,hr⟩ :=
    NLADiagonalProductMatrix.diagonalProgram_matrix_correct d.n d.a d.b (diagonalBase d)
      {ready with pc := 0} rfl hArgs.1 hArgs.2.1 hArgs.2.2.1 hArgs.2.2.2 (Or.inr hA) (Or.inr hB)
  have hmArgs : ready.memory = s.memory := run_memory _ _
  have hrArgs : ready.registers = s.registers := run_reals _ _
  rw [hmArgs] at hValue
  refine ⟨diagonalArguments.length+t+2,final,
    NLAStructuredProductKernelCalls.arguments_kernel_trace diagonalArguments _ s final t he hh,
    by change 4+t+2 ≤ _; omega,hValue,
    Caches.transfer d h (by intro i hlo hhi;exact (hi i (by omega)).trans (hArgsFrame i hlo)),?_,?_,?_⟩
  · intro x hx;exact (hm x hx).trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega)).trans (hArgsFrame i hi')
  · intro i hi';exact (hr i hi').trans (congrFun hrArgs i)

end NLAStoredStructuredProductDiagonalCall
