module

public import SpectralRegularisation.Implementation.StructuredInverseDFSSecondDescentWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSBasicCallsWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSSecondCall
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSNodeModel NLAStructuredInverseDFSNodeFrames NLAStructuredInverseDFSChildModel
  NLAStructuredInverseDFSRetained NLAStructuredInverseDFSRawFrames NLAStructuredInverseDFSRawFrameClients
  NLAStructuredInverseDFSHalf NLAStructuredInverseDFSDescent NLAStructuredInverseDFSReturnTrace
  NLAStructuredInverseDFSFirstDescent NLAStructuredInverseDFSFirstParent NLAStructuredInverseDFSProgram
  NLAStructuredInverseSchurModel NLAStructuredInverseDFSSchurCall
open scoped ComplexOrder

open NLAStructuredInverseDFSSecondDescent NLAStructuredInverseDFSControlStructure

theorem second_descent_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (N n w base cursor depth : ℕ) (hSize : N=n+n) (s : MachineState) (hpc : s.pc=address scheme 6)
    (h : Controls N n w base 1 cursor depth s) (hCache : CacheValues N n w base s) (M : CMatrix n)
    (hChildLeft : readRect s.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n*M=1)
    (hChildRight : M*readRect s.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n=1)
    (hDisp : OriginalDisplacement (firstData N n w base) s.memory M)
    (hPositive : (fromBlocks M (readRect s.memory (upper N n w base) n n)
      (readRect s.memory (lower N n w base) n n) (readRect s.memory (lowerRight N n w base) n n)).PosDef)
    (hApart : ∀ i j : Fin n, leftValues (firstData N n w base) s.memory i ≠ rightValues (firstData N n w base) s.memory j)
    (hInjective : Function.Injective (rightValues (firstData N n w base) s.memory)) (hStack : cursor+3 ≤ base) :
    ∃ ticks final, execute (controller scheme) ticks s=some final ∧ final.pc=address scheme 0 ∧ ticks ≤ secondDescentClock q R N n w base ∧
      EntryInputs n w (NLAStructuredInverseDFSLayout.childBase N n w base) (cursor+3) (depth+1) final ∧
      NodeInput n w (NLAStructuredInverseDFSLayout.childBase N n w base) final.memory ∧
      readRect final.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n=
        readRect final.memory (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n ∧
      Retained (firstData N n w base) final.memory ∧ RawFrame (firstData N n w base) s.memory final.memory ∧
      readRect final.memory (principal N n w base) n n=readRect s.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n ∧
      (∀ i < 3, final.memory (cursor+i)=([N,2,n].getD i 0 : ℝ)) ∧
      (∀ x, (x < inputEnd N w base ∨ secondDescentEnd q R N n w base ≤ x) →
        (x < cursor ∨ cursor+3 ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i)  := by
  obtain ⟨ticks,result,hTrace,ht,hEntry,hChild,hChildA,hRetained,hRaw,hK,hWords,hm,hi,hr⟩ :=
    second_descent_trace scheme hq N n w base cursor depth hSize s h hCache M hChildLeft hChildRight hDisp hPositive hApart hInjective hStack
  have he := controller_chain_execute scheme 6 (address scheme 0) (firstAfterSources scheme) (by decide)
    (by simp [firstAfterSources,NLAStructuredInverseDFSResultCopy.sources]) rfl s result ticks hpc hTrace
  exact ⟨ticks,{result with pc:=address scheme 0},he,rfl,ht,
    ⟨hEntry.dimension,hEntry.width,hEntry.base_eq,hEntry.cursor_eq,hEntry.depth_eq,hEntry.stage_eq,hEntry.zero,hEntry.one,hEntry.two⟩,
    hChild,hChildA,hRetained,hRaw,hK,hWords,hm,hi,hr⟩

end NLAStructuredInverseDFSSecondCall
