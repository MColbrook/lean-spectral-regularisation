module

/- Proof packaging reuses the attributed Lean4.35.0 AsAuxLemma/Closure adapter from FFTClientReferenceCauchyPencilKSMatrixRootWork (Lean FRO2024, Joachim Breitner, Apache2.0). Dependent lets use zetaDelta=true; mkAuxTheorem kernel checks every generated ordinary proof. No native-execution trust, source/header/program or resource change. Zero repeated proof credit. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKSMatrixRootWork
/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairAdjointWork; original source SHA256
8adc007bb07177afdcd199765b3ad63adf7b2cd3f2f0c406ed39c9eb839514d5. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairAdjoint
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot
open NLAFFTClientResolventCofactorPairGeometry NLAFFTClientResolventCofactorPairProgram
open NLAFFTClientResolventCofactorPairCalls NLAFFTClientResolventCofactorPairData NLAFFTClientResolventCofactorPairMetadata

structure Output (radix n r s lambda Q F S queries count B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (pairProgram radix) ticks initial=some final
  pc : final.pc=address radix 2
  cache : Cache n r s lambda Q F S queries count B final
  adjoint : readRect final.memory B s n=(readRect initial.memory S n s)ᴴ
  memory : ∀x,x<B ∨ adjointEnd n s S B ≤ x → final.memory x=initial.memory x
  indices : ∀i,57600 ≤ i → final.indices i=initial.indices i
  reals : ∀i,41 ≤ i → final.registers i=initial.registers i
  clock : ticks ≤ 80*(n+s+1)^2+17

theorem adjoint_execute (radix n r s lambda Q F S queries count B : ℕ)
    (state : MachineState) (hp : state.pc=0)
    (h : Inputs n r s lambda Q F S queries count B state) :
    ∃ticks final,Output radix n r s lambda Q F S queries count B ticks state final := by
  let args:=prepared radix 0 1 adjointAssignments state
  have hSetup : execute (pairProgram radix) 16 state=some args := by
    fft_as_aux_lemma =>
      exact (setup_execution radix 0 1 adjointAssignments (by decide) rfl state (by simpa [address] using hp))
  have hCache:=cache_initialized radix n r s lambda Q F S queries count B state h
  have hInput:=adjoint_arguments radix n r s lambda Q F S queries count B state h
  let start : MachineState:={args with pc:=0}
  have hStartInput : NLARectangularConjugateTranspose.Inputs n s S B start := by
    fft_as_aux_lemma =>
      exact (⟨hInput.rows_eq,hInput.cols_eq,hInput.source_eq,hInput.output_eq⟩)
  obtain ⟨ta,result,he,hh,hpc,hb,hMatrix,hInputs,hMemory,hIndices,hReals⟩:=
    NLARectangularTransposeRoot.transposeProgram_correct n s S B start rfl hStartInput
  let final:=callResult radix 1 2 result
  have hCall : execute (pairProgram radix) (ta+1) args=some final := by
    fft_as_aux_lemma =>
      exact (execute_call radix 1 2 NLARectangularConjugateTranspose.transposeProgram (by decide) rfl
          args result (prepared_pc radix 0 1 adjointAssignments state) ta he hh)
  have hFinalMemory : final.memory=result.memory := by
    fft_as_aux_lemma =>
      exact (callResult_memory radix 1 2 result)
  have hFinalIndices : final.indices=result.indices := by
    fft_as_aux_lemma =>
      exact (callResult_indices radix 1 2 result)
  have hFinalReals : final.registers=result.registers := by
    fft_as_aux_lemma =>
      exact (callResult_reals radix 1 2 result)
  have hStartMemory : start.memory=state.memory := by
    fft_as_aux_lemma =>
      exact (prepared_memory radix 0 1 adjointAssignments state)
  have hCached : Cache n r s lambda Q F S queries count B final := by
    fft_as_aux_lemma =>
      apply cache_high_transfer n r s lambda Q F S queries count B args final hCache
      intro i hi
      exact (congrFun hFinalIndices i).trans (hIndices i (by omega))
  refine ⟨ta+17,final,?_,callResult_pc radix 1 2 result,hCached,?_,?_,?_,?_,?_⟩
  · fft_as_aux_lemma =>
      rw [show ta+17=16+(ta+1) by omega,execute_add,hSetup,Option.bind_some]
      exact hCall
  · fft_as_aux_lemma =>
      simpa only [hFinalMemory,hStartMemory] using hMatrix
  · fft_as_aux_lemma =>
      have hFresh : B ≤ NLARectangularConjugateTranspose.freshBase n s S B := by
        unfold NLARectangularConjugateTranspose.freshBase
        omega
      have hOutEnd:=adjoint_output_end n s S B
      intro x hx
      have hm : result.memory x=start.memory x := by
        rcases hx with hx|hx
        · exact hMemory x (Or.inl hx) (Or.inl (by omega))
        · exact hMemory x (Or.inr (by omega)) (Or.inr hx)
      exact (congrFun hFinalMemory x).trans (hm.trans (congrFun hStartMemory x))
  · fft_as_aux_lemma =>
      intro i hi
      exact (congrFun hFinalIndices i).trans ((hIndices i (by omega)).trans
        (setting_high radix 0 1 adjointAssignments state (Or.inl rfl) i hi))
  · fft_as_aux_lemma =>
      intro i hi
      exact (congrFun hFinalReals i).trans ((hReals i (by omega)).trans
        (congrFun (prepared_reals radix 0 1 adjointAssignments state) i))
  · fft_as_aux_lemma =>
      omega
  
end NLAFFTClientResolventCofactorPairAdjoint
