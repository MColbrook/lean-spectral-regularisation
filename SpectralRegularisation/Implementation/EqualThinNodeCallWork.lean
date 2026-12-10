module

public import SpectralRegularisation.Implementation.EqualThinNodeProgramWork

@[expose] public section

noncomputable section
namespace NLAEqualThinNodeCall
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAThinNodeMaterializeProgram NLAThinNodeMaterializeSetup NLAEqualThinNodeProgram

theorem completion_call (d : Data) (diag : ℕ) (s : MachineState) (h : Caches d s)
    (hDiag : s.indices 2151 = diag) (hSeparated : OutputSeparated d) (hDiagBefore : diag+2*d.n ≤ d.output) :
    ∃ ticks final, ChainExecution [program completionArguments,NLANodewiseCompleteProgram.completeProgram]
      s ticks final ∧ ticks ≤ NLANodewiseCompleteRoot.rootClock d.n+8 ∧
      (∀ i j : Fin d.n, readRect final.memory d.output d.n d.n i j =
        if NLANodewiseQuotient.complexWord s.memory (d.a+2*i.val) =
            NLANodewiseQuotient.complexWord s.memory (d.b+2*j.val)
        then NLANodewiseQuotient.complexWord s.memory (diag+2*i.val)
        else readRect s.memory (freshBase d) d.n d.n i j /
          (NLANodewiseQuotient.complexWord s.memory (d.a+2*i.val)-
            NLANodewiseQuotient.complexWord s.memory (d.b+2*j.val))) ∧ Caches d final ∧
      final.indices 2151 = diag ∧
      (∀ x, x < d.output ∨ d.output+2*d.n*d.n ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 2100 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  let ready := run completionArguments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct completionArguments {s with pc := 0} rfl
  have hArgsFrame (i : ℕ) (hi : 2100 ≤ i) : ready.indices i = s.indices i := by
    apply run_index_outside
    simp [completionArguments,destination]
    omega
  have hRaw : ready.indices 0 = d.n ∧ ready.indices 20 = freshBase d ∧
      ready.indices 21 = d.a ∧ ready.indices 22 = d.b ∧ ready.indices 23 = d.output ∧ ready.indices 24 = diag := by
    simp [ready,completionArguments,run,applyAssignment,value,destination,
      h.n_eq,h.a_eq,h.b_eq,h.output_eq,h.fresh_eq,h.zero,hDiag]
  have hmArgs : ready.memory = s.memory := run_memory _ _
  have hrArgs : ready.registers = s.registers := run_reals _ _
  have hSep : NLANodewiseCompleteGeometry.separated {ready with pc := 0} := by
    intro x hx hout
    simp only [NLANodewiseCompleteGeometry.inputWord,NLANodewiseCompleteGeometry.outputWord,
      hRaw.1,hRaw.2.1,hRaw.2.2.1,hRaw.2.2.2.1,hRaw.2.2.2.2.1,hRaw.2.2.2.2.2] at hx hout
    have hEnd := (original_ends_before_fresh d).2.2.2.2
    rcases hSeparated with ⟨hA,hB⟩
    simp only [Nat.mul_assoc] at hEnd hA hB
    rcases hx with hP|hA'|hB'|hD
    · omega
    · omega
    · omega
    · omega
  obtain ⟨t,final,he,ht,hh,hp,hValue,hm,hFixed,hi,hr⟩ :=
    NLANodewiseCompleteRoot.completeProgram_correct {ready with pc := 0} rfl hSep
  have tailTrace := ChainExecution.cons NLANodewiseCompleteProgram.completeProgram
    [] ready final final t 0 he hh (ChainExecution.nil final)
  refine ⟨6+1+(t+1+0),final,ChainExecution.cons (program completionArguments) _ s ready final 6 _
    heArgs hhArgs tailTrace,?_,?_,?_,?_,?_,?_,?_⟩
  · change t ≤ NLANodewiseCompleteRoot.rootClock (ready.indices 0) at ht
    rw [hRaw.1] at ht
    omega
  · intro i j
    have hv := hValue i.val (by simpa only [hRaw.1] using i.isLt) j.val (by simpa only [hRaw.1] using j.isLt)
    change NLANodewiseQuotient.complexWord final.memory
      (ready.indices 23+2*(i.val*ready.indices 0+j.val)) =
        if NLANodewiseQuotient.complexWord ready.memory (ready.indices 21+2*i.val) =
            NLANodewiseQuotient.complexWord ready.memory (ready.indices 22+2*j.val)
        then NLANodewiseQuotient.complexWord ready.memory (ready.indices 24+2*i.val)
        else NLANodewiseQuotient.complexWord ready.memory
          (ready.indices 20+2*(i.val*ready.indices 0+j.val)) /
          (NLANodewiseQuotient.complexWord ready.memory (ready.indices 21+2*i.val)-
            NLANodewiseQuotient.complexWord ready.memory (ready.indices 22+2*j.val)) at hv
    simpa only [hRaw.1,hRaw.2.1,hRaw.2.2.1,hRaw.2.2.2.1,hRaw.2.2.2.2.1,hRaw.2.2.2.2.2,
      hmArgs,readRect,NLANodewiseQuotient.complexWord,Nat.mul_comm] using hv
  · apply Caches.transfer d h
    intro i hlo hhi
    exact (hi i (by omega)).trans (hArgsFrame i hlo)
  · exact (hi 2151 (by decide)).trans ((hArgsFrame 2151 (by decide)).trans hDiag)
  · intro x hx
    have hn : ¬NLANodewiseCompleteGeometry.outputWord {ready with pc := 0} x := by
      simp only [NLANodewiseCompleteGeometry.outputWord,hRaw.1,hRaw.2.2.2.2.1]
      simp only [Nat.mul_assoc] at hx
      omega
    exact (hm x hn).trans (congrFun hmArgs x)
  · intro i hi'
    exact (hi i (by omega)).trans (hArgsFrame i hi')
  · intro i hi'
    exact (hr i hi').trans (congrFun hrArgs i)

end NLAEqualThinNodeCall
