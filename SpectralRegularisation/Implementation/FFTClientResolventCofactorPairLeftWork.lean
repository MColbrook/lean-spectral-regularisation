module

/- Proof packaging reuses the attributed Lean4.35.0 AsAuxLemma/Closure adapter from FFTClientReferenceCauchyPencilKSMatrixRootWork (Lean FRO2024, Joachim Breitner, Apache2.0). Dependent lets use zetaDelta=true; mkAuxTheorem kernel checks every generated ordinary proof. No native-execution trust, source/header/program or resource change. Zero repeated proof credit. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKSMatrixRootWork
/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairLeftWork; original source SHA256
e227595615d73cf121e90c2f6e39c0b7a3f0420fb7d75fabb0f9cb3fe38672bc. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairArgumentsWork
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairContractWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairLeft
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientResolventCofactorPairGeometry NLAFFTClientResolventCofactorPairProgram
open NLAFFTClientResolventCofactorPairCalls NLAFFTClientResolventCofactorPairData
open NLAFFTClientResolventCofactorPairMetadata NLAFFTClientResolventCofactorPairArguments

structure Output (radix n r s lambda Q F S queries count B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (pairProgram radix) ticks initial=some final
  pc : final.pc=address radix 6
  cache : Cache n r s lambda Q F S queries count B final
  contract : NLAFFTClientResolventCofactorPairContract.Contract false radix n s r count queries lambda Q F B
    (rightEnd radix n r s count S B) (prepared radix 4 5 leftAssignments initial) final
  rightBase : final.indices 57504=NLAFFTClientResolventCofactorPairGeometry.rightBase radix n r s count S B
  rightVectorEnd : final.indices 57505=NLAFFTClientResolventQueryCofactorGeometry.vectorEnd true radix n r count (adjointEnd n s S B)
  rightEnd : final.indices 57506=NLAFFTClientResolventCofactorPairGeometry.rightEnd radix n r s count S B
  memory : ∀x,x<NLAFFTClientResolventCofactorPairGeometry.rightEnd radix n r s count S B ∨
    finalEnd radix n r s count S B ≤ x → final.memory x=initial.memory x
  indices : ∀i,57600 ≤ i → final.indices i=initial.indices i
  reals : ∀i,41 ≤ i → final.registers i=initial.registers i
  clock : ticks ≤ NLAFFTClientResolventQueryCofactorProgram.clock false radix n s r count queries+15

theorem left_execute (radix n r s lambda Q F S queries count B : ℕ) (hRadix : 32 ≤ radix)
    (state : MachineState) (hp : state.pc=address radix 4)
    (h : Cache n r s lambda Q F S queries count B state)
    (hBase : state.indices 15=rightBase radix n r s count S B)
    (hVectorEnd : state.indices 16=NLAFFTClientResolventQueryCofactorGeometry.vectorEnd true radix n r count (adjointEnd n s S B))
    (hEnd : state.indices 17=rightEnd radix n r s count S B)
    (hLambda : lambda+2*n ≤ rightEnd radix n r s count S B) (hF : F+2*r*s ≤ rightEnd radix n r s count S B)
    (hQ : Q+2*n*r ≤ rightEnd radix n r s count S B) (hQueries : queries+2*count ≤ rightEnd radix n r s count S B)
    (hAway : ∀j,j<count → ∀i,i<n → readComplex state.memory queries j≠readComplex state.memory lambda i) :
    ∃ticks final,Output radix n r s lambda Q F S queries count B ticks state final := by
  let args:=prepared radix 4 5 leftAssignments state
  have hSetup : execute (pairProgram radix) 14 state=some args := by
    fft_as_aux_lemma =>
      exact (setup_execution radix 4 5 leftAssignments (by decide) rfl state hp)
  have hArgs:=left_arguments radix n r s lambda Q F S queries count B state h hBase hVectorEnd hEnd
  rcases hArgs with ⟨hn,hk,hlambda,hK,hL,hR,hB,hinner,hcount,hqueries,hSavedBase,hSavedVectorEnd,hSavedEnd⟩
  let start : MachineState:={args with pc:=0}
  have hStartMemory : start.memory=state.memory := by
    fft_as_aux_lemma =>
      exact (prepared_memory radix 4 5 leftAssignments state)
  have hQs : Q+2*NLAFFTClientResolventQueryProductProgram.productRows false n s*r ≤ rightEnd radix n r s count S B := by
    fft_as_aux_lemma =>
      simpa [NLAFFTClientResolventQueryProductProgram.productRows] using hQ
  have hFs : F+2*r*NLAFFTClientResolventQueryProductProgram.productCols false n s ≤ rightEnd radix n r s count S B := by
    fft_as_aux_lemma =>
      simpa [NLAFFTClientResolventQueryProductProgram.productCols] using hF
  have hSH : B+2*n*s ≤ rightEnd radix n r s count S B := by
    fft_as_aux_lemma =>
      exact ((adjoint_output_end n s S B).trans (adjointEnd_le_rightEnd radix n r s count S B))
  obtain ⟨tl,result,hr⟩:=NLAFFTClientResolventQueryCofactorRoot.cofactorProgram_correct false radix n s r count
    queries lambda Q F B (rightEnd radix n r s count S B) hRadix start rfl
    hn hk hlambda hK hL hR hB hinner hcount hqueries hLambda hQs hFs hSH hQueries
    (by simpa only [hStartMemory] using hAway)
  let final:=callResult radix 5 6 result
  have hCall : execute (pairProgram radix) (tl+1) args=some final := by
    fft_as_aux_lemma =>
      exact (execute_call radix 5 6 (NLAFFTClientResolventQueryCofactorProgram.cofactorProgram false radix)
          (by decide) rfl args result (prepared_pc radix 4 5 leftAssignments state) tl hr.execution hr.halted)
  have hContract : NLAFFTClientResolventCofactorPairContract.Contract false radix n s r count queries lambda Q F B
      (rightEnd radix n r s count S B) args final := by
    fft_as_aux_lemma =>
      exact (NLAFFTClientResolventCofactorPairContract.of_root false radix n s r count queries lambda Q F B
          (rightEnd radix n r s count S B) tl args start result final hr rfl (fun _ _=>rfl) (fun _ _=>rfl)
          (callResult_memory radix 5 6 result) (callResult_indices radix 5 6 result) (callResult_reals radix 5 6 result))
  have hCacheArgs : Cache n r s lambda Q F S queries count B args := by
    fft_as_aux_lemma =>
      exact (cache_prepared radix n r s lambda Q F S queries count B 4 5 leftAssignments state h (Or.inr (Or.inl rfl)))
  have hCached : Cache n r s lambda Q F S queries count B final := by
    fft_as_aux_lemma =>
      apply cache_high_transfer n r s lambda Q F S queries count B args final hCacheArgs
      intro i hi
      exact hContract.indices i (by omega)
  refine ⟨tl+15,final,?_,callResult_pc radix 5 6 result,hCached,hContract,?_,?_,?_,?_,?_,?_,?_⟩
  · fft_as_aux_lemma =>
      rw [show tl+15=14+(tl+1) by omega,execute_add,hSetup,Option.bind_some]
      exact hCall
  · fft_as_aux_lemma =>
      exact (hContract.indices 57504 (by decide)).trans hSavedBase
  · fft_as_aux_lemma =>
      exact (hContract.indices 57505 (by decide)).trans hSavedVectorEnd
  · fft_as_aux_lemma =>
      exact (hContract.indices 57506 (by decide)).trans hSavedEnd
  · fft_as_aux_lemma =>
      intro x hx
      exact (hContract.memory x hx).trans (congrFun (prepared_memory radix 4 5 leftAssignments state) x)
  · fft_as_aux_lemma =>
      intro i hi
      exact (hContract.indices i (by omega)).trans
        (setting_high radix 4 5 leftAssignments state (Or.inr (Or.inr (Or.inl rfl))) i hi)
  · fft_as_aux_lemma =>
      intro i hi
      exact (hContract.reals i hi).trans (congrFun (prepared_reals radix 4 5 leftAssignments state) i)
  · fft_as_aux_lemma =>
      have ht:=hr.clock
      omega
  
end NLAFFTClientResolventCofactorPairLeft
