module

public import SpectralRegularisation.Implementation.StructuredInverseAfterChildSyntheticCallWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseAfterChildJoinCall
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLARectangularCropRoot NLAPositiveGramSchur NLAStructuredInverseAfterChildProgram NLAStructuredInverseAfterChildSetup
  NLAStructuredInverseAfterChildModel NLAStructuredInverseAfterChildRepresentation

theorem join_layout (d : Data) (h : Layout d) : NLAStructuredInverseBlockJoinProgram.Layout (joinData d) := by
  have hK := h (d.k,squareWords d) (by simp [rawSpans])
  have hT := h (d.t,squareWords d) (by simp [rawSpans])
  have hOut := h (d.output,2*(d.n+d.n)*(d.n+d.n)) (by simp [rawSpans])
  dsimp only [NLAStructuredInverseBlockJoinProgram.Layout,joinData,
    NLAStructuredInverseSchurProgram.liveEnd,NLAStructuredInverseSchurProgram.schurBase,
    NLAStructuredInverseSchurProgram.correction,NLAStructuredInverseSchurProgram.lowerSolve,
    NLAStructuredInverseSchurProgram.upperSolve,NLAStructuredInverseSchurProgram.schurV,
    NLAStructuredInverseSchurProgram.schurU,NLAStructuredInverseSchurProgram.rightFactor,
    NLAStructuredInverseSchurProgram.leftFactor,NLAStructuredInverseSchurProgram.squareWords,
    NLAStructuredInverseSchurProgram.thinWords,syntheticData,syntheticBase,negativeBase,squareWords] at *
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem join_arguments_values (d : Data) (s : MachineState) (h : Caches d s)
    (hOld : NLAStructuredInverseSchurProgram.Caches (syntheticData d) s) :
    NLAStructuredInverseBlockJoinProgram.Inputs (joinData d) (run joinArguments {s with pc := 0}) := by
  constructor <;> simp [joinArguments,run,applyAssignment,value,destination,joinData,
    h.zero,h.n_eq,h.k_eq,h.t_eq,h.output_eq,hOld.correction_eq,hOld.lowerSolve_eq,hOld.upperSolve_eq,
    hOld.schurBase_eq,hOld.square_eq,NLAStructuredInverseSchurProgram.liveEnd]

theorem join_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (d : Data) (hn : 1 ≤ d.n) (original : ℕ → ℝ) (s : MachineState) (h : Caches d s)
    (hOld : NLAStructuredInverseSchurProgram.Caches (syntheticData d) s) (hLayout : Layout d)
    (hLow : ∀ x, x < d.base → s.memory x = original x)
    (hPT : readRect s.memory (NLAStructuredInverseSchurProgram.lowerSolve (syntheticData d)) d.n d.n =
      readRect original d.p d.n d.n*readRect original d.t d.n d.n)
    (hTQ : readRect s.memory (NLAStructuredInverseSchurProgram.upperSolve (syntheticData d)) d.n d.n =
      readRect original d.t d.n d.n*readRect original d.q d.n d.n)
    (hW : readRect s.memory (NLAStructuredInverseSchurProgram.correction (syntheticData d)) d.n d.n =
      (readRect original d.p d.n d.n*readRect original d.t d.n d.n)*readRect original d.q d.n d.n) :
    ∃ ticks final, ChainExecution [program joinArguments,NLAStructuredInverseBlockJoinProgram.joinProgram scheme] s ticks final ∧
      ticks ≤ NLAStructuredInverseBlockJoinProgram.joinClock d.n+10 ∧
      splitMatrix d.n d.n (NLAMatrixMemoryRefinement.readMatrix final.memory d.output (d.n+d.n)) = fromBlocks
        (readRect original d.k d.n d.n+(readRect original d.p d.n d.n*readRect original d.t d.n d.n)*readRect original d.q d.n d.n)
        (-(readRect original d.p d.n d.n*readRect original d.t d.n d.n))
        (-(readRect original d.t d.n d.n*readRect original d.q d.n d.n))
        (readRect original d.t d.n d.n) ∧
      (∀ x, (x < d.output ∨ d.output+2*(d.n+d.n)*(d.n+d.n) ≤ x) →
        (x < NLAStructuredInverseSchurProgram.liveEnd (syntheticData d) ∨
          NLAStructuredInverseBlockJoinProgram.workspaceEnd (joinData d) ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 4600 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  let arguments := run joinArguments {s with pc := 0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct joinArguments {s with pc := 0} rfl
  have hArgs := join_arguments_values d s h hOld
  have hSource := NLAStructuredInverseBlockJoinSetup.Inputs.transfer (joinData d) hArgs
    (t := {arguments with pc := 0}) (by intro i hlo hhi;rfl)
  obtain ⟨t,final,he,hh,hpc,ht,hBlocks,hm,hi,hr⟩ :=
    NLAStructuredInverseBlockJoinRoot.joinProgram_correct scheme (joinData d) hn {arguments with pc := 0}
      rfl hSource (join_layout d hLayout)
  change t ≤ NLAStructuredInverseBlockJoinProgram.joinClock d.n at ht
  have hmArgs : arguments.memory = s.memory := run_memory _ _
  have hrArgs : arguments.registers = s.registers := run_reals _ _
  have hK := raw_read_frame d original s.memory hLayout hLow d.k d.n d.n (by simp [rawSpans,squareWords])
  have hT := raw_read_frame d original s.memory hLayout hLow d.t d.n d.n (by simp [rawSpans,squareWords])
  rw [hmArgs] at hBlocks hm
  change splitMatrix d.n d.n (NLAMatrixMemoryRefinement.readMatrix final.memory d.output (d.n+d.n)) = fromBlocks
    (readRect s.memory d.k d.n d.n+readRect s.memory (NLAStructuredInverseSchurProgram.correction (syntheticData d)) d.n d.n)
    (-readRect s.memory (NLAStructuredInverseSchurProgram.lowerSolve (syntheticData d)) d.n d.n)
    (-readRect s.memory (NLAStructuredInverseSchurProgram.upperSolve (syntheticData d)) d.n d.n)
    (readRect s.memory d.t d.n d.n) at hBlocks
  rw [hK,hT,hPT,hTQ,hW] at hBlocks
  have hTail := ChainExecution.cons (NLAStructuredInverseBlockJoinProgram.joinProgram scheme) [] arguments final final t 0 he hh (ChainExecution.nil final)
  refine ⟨joinArguments.length+1+(t+1+0),final,
    ChainExecution.cons (program joinArguments) _ s arguments final joinArguments.length _ heArgs hhArgs hTail,
    by have hLength : joinArguments.length = 8 := rfl;omega,hBlocks,hm,?_,?_⟩
  · intro i hi'
    apply (hi i (by omega)).trans
    change (run joinArguments {s with pc := 0}).indices i = s.indices i
    apply run_index_outside
    simp [joinArguments,destination]
    omega
  · intro i hi'
    exact (hr i (by omega)).trans (congrFun hrArgs i)

end NLAStructuredInverseAfterChildJoinCall
