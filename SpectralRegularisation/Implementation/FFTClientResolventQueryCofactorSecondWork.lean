module

/- Proof packaging reuses the attributed Lean4.35.0 AsAuxLemma/Closure adapter from FFTClientReferenceCauchyPencilKSMatrixRootWork (Lean FRO2024, Joachim Breitner, Apache2.0). Dependent lets use zetaDelta=true; mkAuxTheorem kernel checks every generated ordinary proof. No native-execution trust, source/header/program or resource change. Zero repeated proof credit. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKSMatrixRootWork
/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorSecondWork; original source SHA256
d2cfc65fdcf47a8f52cd186fe901847c6ae544c33702316a371f9787ce202ca7. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorArgumentsWork
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorTransportWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorSecond
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientReferenceCauchyQueryLayout NLAFFTClientResolventQueryProductFrames
open NLAFFTClientResolventQueryCofactorGeometry NLAFFTClientResolventQueryCofactorProgram
open NLAFFTClientResolventQueryCofactorCalls NLAFFTClientResolventQueryCofactorData
open NLAFFTClientResolventQueryCofactorMetadata NLAFFTClientResolventQueryCofactorArguments

structure Output (onLeft : Bool) (radix n k p count queries lambda K L R B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (cofactorProgram onLeft radix) ticks initial=some final
  pc : final.pc=address onLeft radix 4
  cache : Cache n k p count queries lambda K L R B final
  cofactor : NLASelectedCofactorBatchContract.Result onLeft k count (productEnd n k B)
    (smallEnd radix n k count B) (prepared onLeft radix 2 3 cofactorAssignments initial) final
  tableCache : final.indices 56510=productEnd n k B
  rowsCache : final.indices 56511=smallEnd radix n k count B
  evaluationCache : final.indices 56512=evaluationBase n k count (productEnd n k B)
  memory : ∀x,x<smallEnd radix n k count B ∨ cofactorEnd radix n k count B ≤ x →
    final.memory x=initial.memory x
  indices : ∀i,56600 ≤ i → final.indices i=initial.indices i
  reals : ∀i,41 ≤ i → final.registers i=initial.registers i
  clock : ticks ≤ NLASelectedCofactorBatchProgram.clock count k+9

theorem second_execute (onLeft : Bool) (radix n k p count queries lambda K L R B : ℕ)
    (s : MachineState) (hpc : s.pc=address onLeft radix 2)
    (h : Cache n k p count queries lambda K L R B s)
    (hT : s.indices 15=productEnd n k B) (hE : s.indices 17=smallEnd radix n k count B)
    (hV : s.indices 16=evaluationBase n k count (productEnd n k B)) :
    ∃ticks final,Output onLeft radix n k p count queries lambda K L R B ticks s final := by
  let args:=prepared onLeft radix 2 3 cofactorAssignments s
  have hSetup : execute (cofactorProgram onLeft radix) 8 s=some args := by
    fft_as_aux_lemma =>
      exact (setup_execution onLeft radix 2 3 cofactorAssignments (by decide) rfl s hpc)
  have hArgs:=cofactor_arguments onLeft radix n k p count queries lambda K L R B s h hT hE hV
  let start : MachineState:={args with pc:=0}
  obtain ⟨tc,result,he,hh,hb,hr⟩:=NLASelectedCofactorBatchRoot.batchProgram_correct onLeft k count
    (productEnd n k B) (smallEnd radix n k count B) start rfl
    hArgs.1 hArgs.2.1 hArgs.2.2.1 hArgs.2.2.2.1 (table_before_cofactor radix n k count B)
  let final:=callResult onLeft radix 3 4 result
  have hCall : execute (cofactorProgram onLeft radix) (tc+1) args=some final := by
    fft_as_aux_lemma =>
      exact (execute_call onLeft radix 3 4 (NLASelectedCofactorBatchProgram.batchProgram onLeft)
          (by decide) rfl args result (prepared_pc onLeft radix 2 3 cofactorAssignments s) tc he hh)
  have hResult : NLASelectedCofactorBatchContract.Result onLeft k count (productEnd n k B)
      (smallEnd radix n k count B) args final := by
    fft_as_aux_lemma =>
      exact (NLAFFTClientResolventQueryCofactorTransport.transport onLeft k count (productEnd n k B)
          (smallEnd radix n k count B) args start result final hr rfl rfl rfl
          (callResult_memory onLeft radix 3 4 result) (callResult_indices onLeft radix 3 4 result)
          (callResult_reals onLeft radix 3 4 result))
  have hCachedArgs : Cache n k p count queries lambda K L R B args := by
    fft_as_aux_lemma =>
      exact (cache_prepared onLeft radix n k p count queries lambda K L R B 2 3 cofactorAssignments s h (Or.inl rfl))
  have hCached : Cache n k p count queries lambda K L R B final := by
    fft_as_aux_lemma =>
      apply cache_high_transfer n k p count queries lambda K L R B args final hCachedArgs
      intro i hi
      exact hResult.indexFrame i (by omega)
  have hMemory : args.memory=s.memory := by
    fft_as_aux_lemma =>
      exact (prepared_memory onLeft radix 2 3 cofactorAssignments s)
  refine ⟨tc+9,final,?_,callResult_pc onLeft radix 3 4 result,hCached,hResult,?_,?_,?_,?_,?_,?_,?_⟩
  · fft_as_aux_lemma =>
      rw [show tc+9=8+(tc+1) by omega,execute_add,hSetup,Option.bind_some]
      exact hCall
  · fft_as_aux_lemma =>
      exact (hResult.indexFrame 56510 (by decide)).trans hArgs.2.2.2.2.1
  · fft_as_aux_lemma =>
      exact (hResult.indexFrame 56511 (by decide)).trans hArgs.2.2.2.2.2.1
  · fft_as_aux_lemma =>
      exact (hResult.indexFrame 56512 (by decide)).trans hArgs.2.2.2.2.2.2
  · fft_as_aux_lemma =>
      intro x hx
      exact (hResult.memoryFrame x hx).trans (congrFun hMemory x)
  · fft_as_aux_lemma =>
      intro i hi
      exact (hResult.indexFrame i (by omega)).trans
        (setting_high onLeft radix 2 3 cofactorAssignments s (Or.inr (Or.inl rfl)) i hi)
  · fft_as_aux_lemma =>
      intro i hi
      exact (hResult.realFrame i hi).trans (congrFun (prepared_reals onLeft radix 2 3 cofactorAssignments s) i)
  · fft_as_aux_lemma =>
      omega
  
end NLAFFTClientResolventQueryCofactorSecond
