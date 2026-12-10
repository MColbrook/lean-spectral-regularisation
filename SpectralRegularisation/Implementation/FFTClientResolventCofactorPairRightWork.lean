module

/- Proof packaging reuses the attributed Lean4.35.0 AsAuxLemma/Closure adapter from FFTClientReferenceCauchyPencilKSMatrixRootWork (Lean FRO2024, Joachim Breitner, Apache2.0). Dependent lets use zetaDelta=true; mkAuxTheorem kernel checks every generated ordinary proof. No native-execution trust, source/header/program or resource change. Zero repeated proof credit. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKSMatrixRootWork
/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairRightWork; original source SHA256
e3bf30da3b3e5ffa3dba0a4c70edda41787c934ac05d9ff58536c4a608494fc8. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairArgumentsWork
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairContractWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairRight
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientResolventCofactorPairGeometry NLAFFTClientResolventCofactorPairProgram
open NLAFFTClientResolventCofactorPairCalls NLAFFTClientResolventCofactorPairData
open NLAFFTClientResolventCofactorPairMetadata NLAFFTClientResolventCofactorPairArguments

structure Output (radix n r s lambda Q F S queries count B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (pairProgram radix) ticks initial=some final
  pc : final.pc=address radix 4
  cache : Cache n r s lambda Q F S queries count B final
  contract : NLAFFTClientResolventCofactorPairContract.Contract true radix n r s count queries lambda F B Q
    (adjointEnd n s S B) (prepared radix 2 3 rightAssignments initial) final
  memory : ∀x,x<adjointEnd n s S B ∨ rightEnd radix n r s count S B ≤ x → final.memory x=initial.memory x
  indices : ∀i,57600 ≤ i → final.indices i=initial.indices i
  reals : ∀i,41 ≤ i → final.registers i=initial.registers i
  clock : ticks ≤ NLAFFTClientResolventQueryCofactorProgram.clock true radix n r s count queries+12

theorem right_execute (radix n r s lambda Q F S queries count B : ℕ) (hRadix : 32 ≤ radix)
    (state : MachineState) (hp : state.pc=address radix 2)
    (h : Cache n r s lambda Q F S queries count B state)
    (hLambda : lambda+2*n ≤ adjointEnd n s S B) (hF : F+2*r*s ≤ adjointEnd n s S B)
    (hQ : Q+2*n*r ≤ adjointEnd n s S B) (hQueries : queries+2*count ≤ adjointEnd n s S B)
    (hAway : ∀j,j<count → ∀i,i<n → readComplex state.memory queries j≠readComplex state.memory lambda i) :
    ∃ticks final,Output radix n r s lambda Q F S queries count B ticks state final := by
  let args:=prepared radix 2 3 rightAssignments state
  have hSetup : execute (pairProgram radix) 11 state=some args := by
    fft_as_aux_lemma =>
      exact (setup_execution radix 2 3 rightAssignments (by decide) rfl state hp)
  have hArgs:=right_arguments radix n r s lambda Q F S queries count B state h
  rcases hArgs with ⟨hn,hk,hlambda,hK,hL,hR,hB,hinner,hcount,hqueries⟩
  let start : MachineState:={args with pc:=0}
  have hStartMemory : start.memory=state.memory := by
    fft_as_aux_lemma =>
      exact (prepared_memory radix 2 3 rightAssignments state)
  have hFs : F+2*NLAFFTClientResolventQueryProductProgram.productRows true n r*s ≤ adjointEnd n s S B := by
    fft_as_aux_lemma =>
      simpa [NLAFFTClientResolventQueryProductProgram.productRows] using hF
  have hSH : B+2*s*NLAFFTClientResolventQueryProductProgram.productCols true n r ≤ adjointEnd n s S B := by
    fft_as_aux_lemma =>
      simpa [NLAFFTClientResolventQueryProductProgram.productCols,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
        adjoint_output_end n s S B
  obtain ⟨tr,result,hr⟩:=NLAFFTClientResolventQueryCofactorRoot.cofactorProgram_correct true radix n r s count
    queries lambda F B Q (adjointEnd n s S B) hRadix start rfl
    hn hk hlambda hK hL hR hB hinner hcount hqueries hLambda hFs hSH hQ hQueries
    (by simpa only [hStartMemory] using hAway)
  let final:=callResult radix 3 4 result
  have hCall : execute (pairProgram radix) (tr+1) args=some final := by
    fft_as_aux_lemma =>
      exact (execute_call radix 3 4 (NLAFFTClientResolventQueryCofactorProgram.cofactorProgram true radix)
          (by decide) rfl args result (prepared_pc radix 2 3 rightAssignments state) tr hr.execution hr.halted)
  have hContract : NLAFFTClientResolventCofactorPairContract.Contract true radix n r s count queries lambda F B Q
      (adjointEnd n s S B) args final := by
    fft_as_aux_lemma =>
      exact (NLAFFTClientResolventCofactorPairContract.of_root true radix n r s count queries lambda F B Q
          (adjointEnd n s S B) tr args start result final hr rfl (fun _ _=>rfl) (fun _ _=>rfl)
          (callResult_memory radix 3 4 result) (callResult_indices radix 3 4 result) (callResult_reals radix 3 4 result))
  have hCacheArgs : Cache n r s lambda Q F S queries count B args := by
    fft_as_aux_lemma =>
      exact (cache_prepared radix n r s lambda Q F S queries count B 2 3 rightAssignments state h (Or.inl rfl))
  have hCached : Cache n r s lambda Q F S queries count B final := by
    fft_as_aux_lemma =>
      apply cache_high_transfer n r s lambda Q F S queries count B args final hCacheArgs
      intro i hi
      exact hContract.indices i (by omega)
  refine ⟨tr+12,final,?_,callResult_pc radix 3 4 result,hCached,hContract,?_,?_,?_,?_⟩
  · fft_as_aux_lemma =>
      rw [show tr+12=11+(tr+1) by omega,execute_add,hSetup,Option.bind_some]
      exact hCall
  · fft_as_aux_lemma =>
      intro x hx
      exact (hContract.memory x hx).trans (congrFun (prepared_memory radix 2 3 rightAssignments state) x)
  · fft_as_aux_lemma =>
      intro i hi
      exact (hContract.indices i (by omega)).trans
        (setting_high radix 2 3 rightAssignments state (Or.inr (Or.inl rfl)) i hi)
  · fft_as_aux_lemma =>
      intro i hi
      exact (hContract.reals i hi).trans (congrFun (prepared_reals radix 2 3 rightAssignments state) i)
  · fft_as_aux_lemma =>
      have ht:=hr.clock
      omega
  
end NLAFFTClientResolventCofactorPairRight
