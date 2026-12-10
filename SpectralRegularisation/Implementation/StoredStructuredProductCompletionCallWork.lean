module

public import SpectralRegularisation.Implementation.StoredStructuredProductSetupWork

@[expose] public section

noncomputable section
namespace NLAStoredStructuredProductCompletionCall
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAStoredStructuredProductProgram NLAStoredStructuredProductSetup

def OutputSeparated (d : Data) : Prop :=
  (d.output+squareWords d ≤ d.nodeA ∨ d.nodeA+2*d.n ≤ d.output) ∧
    (d.output+squareWords d ≤ d.nodeC ∨ d.nodeC+2*d.n ≤ d.output)

theorem completion_call (d : Data) (s : MachineState) (h : Caches d s) (hSeparated : OutputSeparated d) :
    ∃ ticks final, ChainExecution [program completionArguments,NLANodewiseCompleteProgram.completeProgram] s ticks final ∧
      ticks ≤ NLANodewiseCompleteRoot.rootClock d.n+8 ∧
      (∀ i j : Fin d.n, readRect final.memory d.output d.n d.n i j =
        if NLANodewiseQuotient.complexWord s.memory (d.nodeA+2*i.val) =
            NLANodewiseQuotient.complexWord s.memory (d.nodeC+2*j.val)
        then NLANodewiseQuotient.complexWord s.memory (diagonalBase d+2*i.val)
        else readRect s.memory (freshBase d) d.n d.n i j/
          (NLANodewiseQuotient.complexWord s.memory (d.nodeA+2*i.val)-
            NLANodewiseQuotient.complexWord s.memory (d.nodeC+2*j.val))) ∧
      Caches d final ∧
      (∀ x, x < d.output ∨ d.output+squareWords d ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 3500 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  let ready := run completionArguments {s with pc := 0}
  have hArgsFrame (i : ℕ) (hi : 3500 ≤ i) : ready.indices i = s.indices i := by
    apply run_index_outside
    simp [completionArguments,destination]
    omega
  have hRaw : ready.indices 0 = d.n ∧ ready.indices 20 = freshBase d ∧
      ready.indices 21 = d.nodeA ∧ ready.indices 22 = d.nodeC ∧
      ready.indices 23 = d.output ∧ ready.indices 24 = diagonalBase d := by
    simp [ready,completionArguments,run,applyAssignment,value,destination,
      h.n_eq,h.nodeA_eq,h.nodeC_eq,h.output_eq,h.fresh_eq,h.diagonal_eq,h.zero]
  have hmArgs : ready.memory = s.memory := run_memory _ _
  have hrArgs : ready.registers = s.registers := run_reals _ _
  have hOut : d.output+squareWords d ≤ freshBase d := by unfold freshBase;omega
  have hSep : NLANodewiseCompleteGeometry.separated {ready with pc := 0} := by
    intro x hx hout
    simp only [NLANodewiseCompleteGeometry.inputWord,NLANodewiseCompleteGeometry.outputWord,
      hRaw.1,hRaw.2.1,hRaw.2.2.1,hRaw.2.2.2.1,hRaw.2.2.2.2.1,hRaw.2.2.2.2.2] at hx hout
    rcases hSeparated with ⟨hA,hC⟩
    simp only [squareWords,Nat.mul_assoc] at hOut hA hC
    rcases hx with hNum|hNodeA|hNodeC|hDiagonal
    · omega
    · omega
    · omega
    · simp only [diagonalBase,squareWords] at hDiagonal
      omega
  obtain ⟨t,final,he,ht,hh,hpc,hValue,hm,hFixed,hi,hr⟩ :=
    NLANodewiseCompleteRoot.completeProgram_correct {ready with pc := 0} rfl hSep
  refine ⟨completionArguments.length+t+2,final,
    NLAStructuredProductKernelCalls.arguments_kernel_trace completionArguments _ s final t he hh,
    ?_,?_,Caches.transfer d h (by intro i hlo hhi;exact (hi i (by omega)).trans (hArgsFrame i hlo)),?_,?_,?_⟩
  · change t ≤ NLANodewiseCompleteRoot.rootClock (ready.indices 0) at ht
    rw [hRaw.1] at ht
    change 6+t+2 ≤ _
    omega
  · intro i j
    have hv := hValue i.val (by simpa only [hRaw.1] using i.isLt) j.val (by simpa only [hRaw.1] using j.isLt)
    change NLANodewiseQuotient.complexWord final.memory
      (ready.indices 23+2*(i.val*ready.indices 0+j.val)) =
        if NLANodewiseQuotient.complexWord ready.memory (ready.indices 21+2*i.val) =
            NLANodewiseQuotient.complexWord ready.memory (ready.indices 22+2*j.val)
        then NLANodewiseQuotient.complexWord ready.memory (ready.indices 24+2*i.val)
        else NLANodewiseQuotient.complexWord ready.memory
          (ready.indices 20+2*(i.val*ready.indices 0+j.val))/
          (NLANodewiseQuotient.complexWord ready.memory (ready.indices 21+2*i.val)-
            NLANodewiseQuotient.complexWord ready.memory (ready.indices 22+2*j.val)) at hv
    simpa only [hRaw.1,hRaw.2.1,hRaw.2.2.1,hRaw.2.2.2.1,hRaw.2.2.2.2.1,hRaw.2.2.2.2.2,
      hmArgs,readRect,NLANodewiseQuotient.complexWord,Nat.mul_comm] using hv
  · intro x hx
    have hn : ¬NLANodewiseCompleteGeometry.outputWord {ready with pc := 0} x := by
      simp only [NLANodewiseCompleteGeometry.outputWord,hRaw.1,hRaw.2.2.2.2.1]
      simp only [squareWords,Nat.mul_assoc] at hx
      omega
    exact (hm x hn).trans (congrFun hmArgs x)
  · intro i hi';exact (hi i (by omega)).trans (hArgsFrame i hi')
  · intro i hi';exact (hr i hi').trans (congrFun hrArgs i)

end NLAStoredStructuredProductCompletionCall
