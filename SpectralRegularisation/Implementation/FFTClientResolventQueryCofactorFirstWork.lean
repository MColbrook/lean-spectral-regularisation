module

/- Proof packaging reuses the attributed Lean4.35.0 AsAuxLemma/Closure adapter from FFTClientReferenceCauchyPencilKSMatrixRootWork (Lean FRO2024, Joachim Breitner, Apache2.0). Dependent lets use zetaDelta=true; mkAuxTheorem kernel checks every generated ordinary proof. No native-execution trust, source/header/program or resource change. Zero repeated proof credit. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKSMatrixRootWork
/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorFirstWork; original source SHA256
c28be830301398aae65368ebe339caaec48def65d6d25fceb119188d832590d8. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorMetadataWork
public import SpectralRegularisation.Implementation.FFTClientResolventQuerySmallRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorFirst
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientReferenceCauchyQueryLayout NLAFFTClientResolventQueryProductFrames
open NLAFFTClientResolventQueryProductAlgebra NLAGeneralRectangularProductWords
open NLAFFTClientResolventQueryCofactorGeometry NLAFFTClientResolventQueryCofactorProgram
open NLAFFTClientResolventQueryCofactorCalls NLAFFTClientResolventQueryCofactorData NLAFFTClientResolventQueryCofactorMetadata

structure Output (onLeft : Bool) (radix n k p count queries lambda K L R B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (cofactorProgram onLeft radix) ticks initial=some final
  pc : final.pc=address onLeft radix 2
  cache : Cache n k p count queries lambda K L R B final
  queryCount : final.indices 0=count
  size : final.indices 1=k
  table : final.indices 15=productEnd n k B
  valueBase : final.indices 16=evaluationBase n k count (productEnd n k B)
  frontier : final.indices 17=smallEnd radix n k count B
  values : ∀row,row<k → ∀col,col<k → ∀j,j<count →
    readComplex final.memory (productEnd n k B) (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row col j)=
      (if row=col then 1 else 0)-pencilValue onLeft n k p queries lambda K L R row col j initial.memory
  products : ∀row,row<NLAFFTClientResolventQueryProductProgram.productRows onLeft n k →
    ∀col,col<NLAFFTClientResolventQueryProductProgram.productCols onLeft n k →
    readComplex final.memory B (row*NLAFFTClientResolventQueryProductProgram.productCols onLeft n k+col)=
      entryValue initial.memory (NLAFFTClientResolventQueryProductProgram.productCols onLeft n k) p K L row col
  denominators : ∀j,j<count → readComplex final.memory (p0Base n k count (productEnd n k B)) j=
    (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex initial.memory lambda)).eval
      (readComplex initial.memory queries j)
  memory : ∀x,x<B ∨ smallEnd radix n k count B ≤ x → final.memory x=initial.memory x
  indices : ∀i,56600 ≤ i → final.indices i=initial.indices i
  reals : ∀i,41 ≤ i → final.registers i=initial.registers i
  clock : ticks ≤ NLAFFTClientResolventQuerySmallProgram.clock onLeft radix n k p count queries+13

theorem first_execute (onLeft : Bool) (radix n k p count queries lambda K L R B : ℕ)
    (hRadix : 32 ≤ radix) (s : MachineState) (hpc : s.pc=0)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hinner : s.indices 47608=p) (hcount : s.indices 47609=count) (hqueries : s.indices 47610=queries)
    (hLambda : lambda+2*n ≤ B) (hKs : K+2*NLAFFTClientResolventQueryProductProgram.productRows onLeft n k*p ≤ B)
    (hLs : L+2*p*NLAFFTClientResolventQueryProductProgram.productCols onLeft n k ≤ B) (hRs : R+2*n*k ≤ B)
    (hQueries : queries+2*count ≤ B)
    (hAway : ∀j,j<count → ∀i,i<n → readComplex s.memory queries j≠readComplex s.memory lambda i) :
    ∃ticks final,Output onLeft radix n k p count queries lambda K L R B ticks s final := by
  let args:=prepared onLeft radix 0 1 cacheAssignments s
  have hSetup : execute (cofactorProgram onLeft radix) 12 s=some args := by
    fft_as_aux_lemma =>
      exact (setup_execution onLeft radix 0 1 cacheAssignments (by decide) rfl s (by simpa [address] using hpc))
  have hCache:=cache_initialized onLeft radix n k p count queries lambda K L R B s
    hn hk hinner hcount hqueries hlambda hK hL hR hB
  let start : MachineState:={args with pc:=0}
  have hLow : ∀i,i<56500 → start.indices i=s.indices i := by
    fft_as_aux_lemma =>
      intro i hi
      exact cache_preserves_low onLeft radix s i hi
  have hStartMemory : start.memory=s.memory := by
    fft_as_aux_lemma =>
      exact (prepared_memory onLeft radix 0 1 cacheAssignments s)
  obtain ⟨ts,result,hs⟩:=NLAFFTClientResolventQuerySmallRoot.matrixProgram_correct onLeft
    radix n k p count queries lambda K L R B hRadix start rfl
    ((hLow 47600 (by decide)).trans hn) ((hLow 47601 (by decide)).trans hk)
    ((hLow 47602 (by decide)).trans hlambda) ((hLow 47603 (by decide)).trans hK)
    ((hLow 47604 (by decide)).trans hL) ((hLow 47605 (by decide)).trans hR)
    ((hLow 47606 (by decide)).trans hB) ((hLow 47608 (by decide)).trans hinner)
    ((hLow 47609 (by decide)).trans hcount) ((hLow 47610 (by decide)).trans hqueries)
    hLambda hKs hLs hRs hQueries (by simpa only [hStartMemory] using hAway)
  let final:=callResult onLeft radix 1 2 result
  have hCall : execute (cofactorProgram onLeft radix) (ts+1) args=some final := by
    fft_as_aux_lemma =>
      exact (execute_call onLeft radix 1 2 (NLAFFTClientResolventQuerySmallProgram.matrixProgram onLeft radix)
          (by decide) rfl args result (prepared_pc onLeft radix 0 1 cacheAssignments s)
          ts hs.execution hs.halted)
  have hFinalMemory : final.memory=result.memory := by
    fft_as_aux_lemma =>
      exact (callResult_memory onLeft radix 1 2 result)
  have hFinalIndices : final.indices=result.indices := by
    fft_as_aux_lemma =>
      exact (callResult_indices onLeft radix 1 2 result)
  have hFinalReals : final.registers=result.registers := by
    fft_as_aux_lemma =>
      exact (callResult_reals onLeft radix 1 2 result)
  have hCached : Cache n k p count queries lambda K L R B final := by
    fft_as_aux_lemma =>
      apply cache_high_transfer n k p count queries lambda K L R B args final hCache
      intro i hi
      exact (congrFun hFinalIndices i).trans (hs.indices i (by omega))
  refine ⟨ts+13,final,?_,callResult_pc onLeft radix 1 2 result,hCached,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · fft_as_aux_lemma =>
      rw [show ts+13=12+(ts+1) by omega,execute_add,hSetup,Option.bind_some]
      exact hCall
  · fft_as_aux_lemma =>
      exact (congrFun hFinalIndices 0).trans hs.queryCount
  · fft_as_aux_lemma =>
      exact (congrFun hFinalIndices 1).trans hs.size
  · fft_as_aux_lemma =>
      exact (congrFun hFinalIndices 15).trans hs.table
  · fft_as_aux_lemma =>
      exact (congrFun hFinalIndices 16).trans hs.valueBase
  · fft_as_aux_lemma =>
      exact (congrFun hFinalIndices 17).trans hs.frontier
  · fft_as_aux_lemma =>
      simpa only [hFinalMemory,hStartMemory] using hs.values
  · fft_as_aux_lemma =>
      simpa only [hFinalMemory,hStartMemory] using hs.products
  · fft_as_aux_lemma =>
      simpa only [hFinalMemory,hStartMemory] using hs.denominators
  · fft_as_aux_lemma =>
      intro x hx
      exact (congrFun hFinalMemory x).trans
        ((hs.memory x hx).trans (congrFun hStartMemory x))
  · fft_as_aux_lemma =>
      intro i hi
      exact (congrFun hFinalIndices i).trans ((hs.indices i (by omega)).trans
        (setting_high onLeft radix 0 1 cacheAssignments s (Or.inl rfl) i hi))
  · fft_as_aux_lemma =>
      intro i hi
      exact (congrFun hFinalReals i).trans ((hs.reals i (by omega)).trans
        (congrFun (prepared_reals onLeft radix 0 1 cacheAssignments s) i))
  · fft_as_aux_lemma =>
      have ht:=hs.clock
      omega
  
end NLAFFTClientResolventQueryCofactorFirst
