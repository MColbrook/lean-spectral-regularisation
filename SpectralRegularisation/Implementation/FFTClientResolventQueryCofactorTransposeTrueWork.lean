module

/- Proof packaging reuses the attributed Lean4.35.0 AsAuxLemma/Closure adapter from FFTClientReferenceCauchyPencilKSMatrixRootWork (Lean FRO2024, Joachim Breitner, Apache2.0). Dependent lets use zetaDelta=true; mkAuxTheorem kernel checks every generated ordinary proof. No native-execution trust, source/header/program or resource change. Zero repeated proof credit. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKSMatrixRootWork
/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorTransposeTrueWork; original source SHA256
538079b6ad6cdcf1398742a482b7ffa91de50d9c1ca0f94da67050934c6226ad. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorTransposeDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorTransposeTrue
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientResolventQueryCofactorGeometry NLAFFTClientResolventQueryCofactorMeaning
open NLAFFTClientResolventQueryCofactorProgram NLAFFTClientResolventQueryCofactorCalls
open NLAFFTClientResolventQueryCofactorData NLAFFTClientResolventQueryCofactorMetadata
open NLAFFTClientResolventQueryCofactorArguments NLAFFTClientResolventQueryCofactorTransposeData

theorem transpose_true_execute (radix n k p count queries lambda K L R B : ℕ)
    (s : MachineState) (hp : s.pc=address true radix 4)
    (h : Cache n k p count queries lambda K L R B s)
    (hRows : s.indices 56511=smallEnd radix n k count B)
    (hEnd : s.indices 17=cofactorEnd radix n k count B) :
    ∃ticks final,Output true radix n k p count queries lambda K L R B ticks s final := by
  let args:=prepared true radix 4 5 (transposeAssignments true) s
  have hSetup : execute (cofactorProgram true radix) 7 s=some args := by
    fft_as_aux_lemma =>
      exact (setup_execution true radix 4 5 (transposeAssignments true) (by decide) rfl s hp)
  have hArgs:=transpose_arguments true radix n k p count queries lambda K L R B s h hRows hEnd
  let start : MachineState:={args with pc:=0}
  have hInput : NLAOrdinaryRectangularTransposeData.Inputs count k
      (smallEnd radix n k count B) (cofactorEnd radix n k count B) start := by
    fft_as_aux_lemma =>
      have ht:=hArgs.2.2 rfl
      exact ⟨ht.rowCount,ht.columnCount,ht.sourceBase,ht.outputBase⟩
  obtain ⟨tt,result,he,hh,hpc,hb,hr0,hr1,hr16,hr17,hValues,hMemory,hIndices,hReals⟩:=
    NLAOrdinaryRectangularTransposeExecution.transposeProgram_correct count k
      (smallEnd radix n k count B) (cofactorEnd radix n k count B)
      (transpose_separate radix n k count B) start rfl hInput
  let final:=callResult true radix 5 6 result
  have hCall : execute (cofactorProgram true radix) (tt+1) args=some final := by
    fft_as_aux_lemma =>
      exact (execute_call true radix 5 6 NLAOrdinaryRectangularTransposeProgram.transposeProgram
          (by decide) rfl args result (prepared_pc true radix 4 5 (transposeAssignments true) s)
          tt he hh)
  have hFinalMemory : final.memory=result.memory := by
    fft_as_aux_lemma =>
      exact (callResult_memory true radix 5 6 result)
  have hFinalIndices : final.indices=result.indices := by
    fft_as_aux_lemma =>
      exact (callResult_indices true radix 5 6 result)
  have hFinalReals : final.registers=result.registers := by
    fft_as_aux_lemma =>
      exact (callResult_reals true radix 5 6 result)
  have hStartMemory : start.memory=s.memory := by
    fft_as_aux_lemma =>
      exact (prepared_memory true radix 4 5 (transposeAssignments true) s)
  have hCachedArgs : Cache n k p count queries lambda K L R B args := by
    fft_as_aux_lemma =>
      exact (cache_prepared true radix n k p count queries lambda K L R B 4 5
          (transposeAssignments true) s h (Or.inr (Or.inl rfl)))
  have hCached : Cache n k p count queries lambda K L R B final := by
    fft_as_aux_lemma =>
      apply cache_high_transfer n k p count queries lambda K L R B args final hCachedArgs
      intro i hi
      exact (congrFun hFinalIndices i).trans (hIndices i (by omega))
  refine ⟨tt+8,final,?_,callResult_pc true radix 5 6 result,hCached,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · fft_as_aux_lemma =>
      rw [show tt+8=7+(tt+1) by omega,execute_add,hSetup,Option.bind_some]
      exact hCall
  · fft_as_aux_lemma =>
      exact (congrFun hFinalIndices 56514).trans
        ((hIndices 56514 (by decide)).trans hArgs.2.1)
  · fft_as_aux_lemma =>
      exact (congrFun hFinalIndices 17).trans hr17
  · fft_as_aux_lemma =>
      exact (congrFun hFinalIndices 17).trans hr17
  · fft_as_aux_lemma =>
      intro node hn i hi
      have hv:=hValues i hi node hn
      change readComplex result.memory (cofactorEnd radix n k count B) (count*i+node)=
        readComplex start.memory (smallEnd radix n k count B) (k*node+i) at hv
      rw [hStartMemory] at hv
      simpa [vectorBase,selectedIndex,hFinalMemory,Nat.mul_comm] using hv
  · fft_as_aux_lemma =>
      intro x hx
      exact (congrFun hFinalMemory x).trans
        ((hMemory x hx).trans (congrFun hStartMemory x))
  · fft_as_aux_lemma =>
      intro i hi
      exact (congrFun hFinalIndices i).trans ((hIndices i (by omega)).trans
        (setting_high true radix 4 5 (transposeAssignments true) s
          (Or.inr (Or.inr (Or.inl rfl))) i hi))
  · fft_as_aux_lemma =>
      intro i hi
      exact (congrFun hFinalReals i).trans ((hReals i (by omega)).trans
        (congrFun (prepared_reals true radix 4 5 (transposeAssignments true) s) i))
  · fft_as_aux_lemma =>
      simpa using Nat.add_le_add_right hb 8
  
end NLAFFTClientResolventQueryCofactorTransposeTrue
