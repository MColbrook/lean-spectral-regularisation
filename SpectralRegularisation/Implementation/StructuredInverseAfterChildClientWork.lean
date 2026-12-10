module

public import SpectralRegularisation.Implementation.StructuredInverseAfterChildFirstPhaseWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseAfterChildClient
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAMatrixMemoryRefinement NLAPositiveGramSchur NLAFastGramInverseAlgebra NLAStructuredInverseAfterChildFirstPhase

/-- Actual inverse of the original matrix, with all after-child algebra laws
derived from the first phase's retained ordinary arrays and the second child.
The whole recursive controller has not yet been supplied by this client. -/
theorem afterChildProgram_inverse_from_first_phase {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (f : NLAStructuredInverseSchurProgram.Data) (hn : 1 ≤ f.n) (childInverse base output : ℕ)
    (original : ℕ → ℝ) (s : MachineState) (hp : s.pc = 0)
    (hInput : NLAStructuredInverseAfterChildProgram.Inputs (fromFirstData f childInverse base output) s)
    (hAfterLayout : NLAStructuredInverseAfterChildProgram.Layout (fromFirstData f childInverse base output))
    (hFirstLayout : NLAStructuredInverseSchurProgram.Layout f) (M : CMatrix f.n)
    (hKM : readRect original f.k f.n f.n*M = 1) (hMK : M*readRect original f.k f.n f.n = 1)
    (hDisp : NLAStructuredInverseSchurModel.OriginalDisplacement f original M)
    (hLive : NLAStructuredInverseSchurRepresentation.LiveValues f original s)
    (hP : readRect s.memory (NLAStructuredInverseSchurProgram.upperSolve f) f.n f.n = NLAStructuredInverseSchurModel.P f original)
    (hQ : readRect s.memory (NLAStructuredInverseSchurProgram.lowerSolve f) f.n f.n = NLAStructuredInverseSchurModel.Q f original)
    (hS : readRect s.memory (NLAStructuredInverseSchurProgram.schurBase f) f.n f.n = NLAStructuredInverseSchurModel.S f original)
    (hTS : readRect s.memory childInverse f.n f.n*readRect s.memory (NLAStructuredInverseSchurProgram.schurBase f) f.n f.n = 1)
    (hST : readRect s.memory (NLAStructuredInverseSchurProgram.schurBase f) f.n f.n*readRect s.memory childInverse f.n f.n = 1)
    (hApart : ∀ i j : Fin f.n, NLAStructuredInverseSchurModel.leftValues f original i ≠ NLAStructuredInverseSchurModel.rightValues f original j)
    (hInjective : Function.Injective (NLAStructuredInverseSchurModel.leftValues f original))
    (A : CMatrix (f.n+f.n))
    (hA : splitMatrix f.n f.n A = fromBlocks M (readRect original f.b f.n f.n)
      (readRect original f.c f.n f.n) (readRect original f.lowerRight f.n f.n)) :
    ∃ ticks final, execute (NLAStructuredInverseAfterChildProgram.afterChildProgram scheme) ticks s = some final ∧
      Halted (NLAStructuredInverseAfterChildProgram.afterChildProgram scheme) final ∧
      final.pc = programSize (NLAStructuredInverseAfterChildProgram.sources scheme) ∧
      ticks ≤ NLAStructuredInverseAfterChildProgram.afterChildClock q R (fromFirstData f childInverse base output) ∧
      readMatrix final.memory output (f.n+f.n)*A = 1 ∧ A*readMatrix final.memory output (f.n+f.n) = 1 ∧
      (∀ x, (x < output ∨ output+2*(f.n+f.n)*(f.n+f.n) ≤ x) →
        (x < base ∨ NLAStructuredInverseAfterChildTrace.workspaceEnd q R (fromFirstData f childInverse base output) ≤ x) →
          final.memory x = s.memory x) ∧
      (∀ i, 4700 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  have hAlg := algebra_from_first_phase f childInverse base output original s hFirstLayout M hKM hMK hDisp hLive hP hQ hS hTS hST
  have hNodes := NLAStructuredInverseSchurRepresentation.LiveValues.nodes f original s hLive hFirstLayout
  have hCurrentApart : ∀ i j : Fin f.n,
      NLAStructuredInverseAfterChildModel.leftValues (fromFirstData f childInverse base output) s.memory i ≠
      NLAStructuredInverseAfterChildModel.rightValues (fromFirstData f childInverse base output) s.memory j := by
    intro i j
    change NLAStructuredInverseSchurModel.leftValues f s.memory i ≠ NLAStructuredInverseSchurModel.rightValues f s.memory j
    rw [hNodes.1,hNodes.2]
    exact hApart i j
  have hCurrentInjective : Function.Injective (NLAStructuredInverseAfterChildModel.leftValues (fromFirstData f childInverse base output) s.memory) := by
    change Function.Injective (NLAStructuredInverseSchurModel.leftValues f s.memory)
    rw [hNodes.1]
    exact hInjective
  obtain ⟨ticks,final,he,hh,hpc,ht,hBlocks,hm,hi,hr⟩ :=
    NLAStructuredInverseAfterChildRoot.afterChildProgram_correct scheme hq (fromFirstData f childInverse base output)
      hn s hp hInput hAfterLayout hAlg hCurrentApart hCurrentInjective
  have hK : readRect s.memory f.k f.n f.n = readRect original f.k f.n f.n :=
    NLASkinnyDenseSetup.readRect_low_frame original s.memory f.k f.n f.n f.base hFirstLayout.1 hLive.source_memory
  change splitMatrix f.n f.n (readMatrix final.memory output (f.n+f.n)) = fromBlocks
    (readRect s.memory f.k f.n f.n+
      (readRect s.memory (NLAStructuredInverseSchurProgram.upperSolve f) f.n f.n*readRect s.memory childInverse f.n f.n)*
        readRect s.memory (NLAStructuredInverseSchurProgram.lowerSolve f) f.n f.n)
    (-(readRect s.memory (NLAStructuredInverseSchurProgram.upperSolve f) f.n f.n*readRect s.memory childInverse f.n f.n))
    (-(readRect s.memory childInverse f.n f.n*readRect s.memory (NLAStructuredInverseSchurProgram.lowerSolve f) f.n f.n))
    (readRect s.memory childInverse f.n f.n) at hBlocks
  rw [hK,hP,hQ] at hBlocks
  have hTSOriginal : readRect s.memory childInverse f.n f.n*
      (readRect original f.lowerRight f.n f.n-(readRect original f.c f.n f.n*readRect original f.k f.n f.n)*
        readRect original f.b f.n f.n) = 1 := by rw [hS] at hTS;exact hTS
  have hInverse := NLAStructuredInverseBlockProducts.assembled_blocks_inverse M
    (readRect original f.k f.n f.n) (readRect original f.lowerRight f.n f.n) (readRect s.memory childInverse f.n f.n)
    (readRect original f.b f.n f.n) (readRect original f.c f.n f.n) hKM hTSOriginal
  have hLeft : splitMatrix f.n f.n (readMatrix final.memory output (f.n+f.n)*A) = 1 := by
    rw [split_mul,hBlocks,hA]
    exact hInverse.1
  have hRight : splitMatrix f.n f.n (A*readMatrix final.memory output (f.n+f.n)) = 1 := by
    rw [split_mul,hBlocks,hA]
    exact hInverse.2
  refine ⟨ticks,final,he,hh,hpc,ht,?_,?_,hm,hi,hr⟩
  · have hResult := congrArg (mergeMatrix f.n f.n) hLeft
    simpa only [merge_split,merge_one] using hResult
  · have hResult := congrArg (mergeMatrix f.n f.n) hRight
    simpa only [merge_split,merge_one] using hResult

end NLAStructuredInverseAfterChildClient
