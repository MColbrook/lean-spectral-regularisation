module

/- Proof packaging reuses the attributed Lean4.35.0 AsAuxLemma/Closure adapter from FFTClientReferenceCauchyPencilKSMatrixRootWork (Lean FRO2024, Joachim Breitner, Apache2.0). Dependent lets use zetaDelta=true; mkAuxTheorem kernel checks every generated ordinary proof. No native-execution trust, source/header/program or resource change. Zero repeated proof credit. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKSMatrixRootWork
/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorRootWork; original source SHA256
5bb82855cbd01e8d93ac41cd7cf3d3d5f2b242b27f3c2a9ce7d2000e28d268fb. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorTailFramesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientReferenceCauchyQueryLayout NLAFFTClientResolventQueryProductFrames
open NLAFFTClientResolventQueryProductAlgebra NLAGeneralRectangularProductWords
open NLAFFTClientResolventQueryCofactorGeometry NLAFFTClientResolventQueryCofactorMeaning NLAFFTClientResolventQueryCofactorFrames
open NLAFFTClientResolventQueryCofactorProgram NLAFFTClientResolventQueryCofactorCalls NLAFFTClientResolventQueryCofactorTailFrames

structure Output (onLeft : Bool) (radix n k p count queries lambda K L R B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (cofactorProgram onLeft radix) ticks initial=some final
  halted : Halted (cofactorProgram onLeft radix) final
  returned : NLAFFTClientResolventQueryCofactorReturn.Returned onLeft radix n k count B final
  selected : ∀node,node<count → SelectedVectors onLeft n k p count queries lambda K L R node
    (vectorBase onLeft radix n k count B) initial.memory final.memory
  smallMatrices : ∀row,row<k → ∀col,col<k → ∀j,j<count →
    readComplex final.memory (productEnd n k B) (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row col j)=
      (if row=col then 1 else 0)-pencilValue onLeft n k p queries lambda K L R row col j initial.memory
  products : ∀row,row<NLAFFTClientResolventQueryProductProgram.productRows onLeft n k →
    ∀col,col<NLAFFTClientResolventQueryProductProgram.productCols onLeft n k →
    readComplex final.memory B (row*NLAFFTClientResolventQueryProductProgram.productCols onLeft n k+col)=
      entryValue initial.memory (NLAFFTClientResolventQueryProductProgram.productCols onLeft n k) p K L row col
  denominators : ∀j,j<count → readComplex final.memory (p0Base n k count (productEnd n k B)) j=
    (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex initial.memory lambda)).eval
      (readComplex initial.memory queries j)
  memory : ∀x,x<B ∨ finalEnd onLeft radix n k count B ≤ x → final.memory x=initial.memory x
  indices : ∀i,56600 ≤ i → final.indices i=initial.indices i
  reals : ∀i,41 ≤ i → final.registers i=initial.registers i
  clock : ticks ≤ NLAFFTClientResolventQueryCofactorProgram.clock onLeft radix n k p count queries

theorem cofactorProgram_correct (onLeft : Bool) (radix n k p count queries lambda K L R B : ℕ)
    (hRadix : 32 ≤ radix) (s : MachineState) (hp : s.pc=0)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hinner : s.indices 47608=p) (hcount : s.indices 47609=count) (hqueries : s.indices 47610=queries)
    (hLambda : lambda+2*n ≤ B) (hKs : K+2*NLAFFTClientResolventQueryProductProgram.productRows onLeft n k*p ≤ B)
    (hLs : L+2*p*NLAFFTClientResolventQueryProductProgram.productCols onLeft n k ≤ B) (hRs : R+2*n*k ≤ B)
    (hQueries : queries+2*count ≤ B)
    (hAway : ∀j,j<count → ∀i,i<n → readComplex s.memory queries j≠readComplex s.memory lambda i) :
    ∃ticks final,Output onLeft radix n k p count queries lambda K L R B ticks s final := by
  obtain ⟨tf,f,hf⟩:=NLAFFTClientResolventQueryCofactorFirst.first_execute onLeft radix n k p count
    queries lambda K L R B hRadix s hp hn hk hlambda hK hL hR hB hinner hcount hqueries
    hLambda hKs hLs hRs hQueries hAway
  obtain ⟨tc,c,hc⟩:=NLAFFTClientResolventQueryCofactorSecond.second_execute onLeft radix n k p count
    queries lambda K L R B f hf.pc hf.cache hf.table hf.frontier hf.valueBase
  obtain ⟨tt,t,ht⟩:=NLAFFTClientResolventQueryCofactorTranspose.transpose_execute onLeft radix n k p count
    queries lambda K L R B c hc.pc hc.cache hc.rowsCache hc.cofactor.returned.workspaceEnd hc.cofactor.returned.rowEnd
  obtain ⟨z,hz⟩:=NLAFFTClientResolventQueryCofactorReturn.return_execute onLeft radix n k p count
    queries lambda K L R B t ht.pc ht.cache ht.base ht.vectorEnd ht.fullEnd
  refine ⟨tf+(tc+(tt+7)),z,?_,program_halted onLeft radix z hz.pc,hz.returned,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · fft_as_aux_lemma =>
      rw [execute_add,hf.execution,Option.bind_some,execute_add,hc.execution,Option.bind_some,
        execute_add,ht.execution,Option.bind_some]
      exact hz.execution
  · fft_as_aux_lemma =>
      intro node hnode
      exact selected_vectors onLeft radix n k p count queries lambda K L R B tf tc tt node
        s f c t z hf hc ht hz hnode
  · fft_as_aux_lemma =>
      intro row hrow col hcol j hj
      have hi:=table_index_lt k count j row col hj hrow hcol
      have he : productEnd n k B+2*(count*k*k) ≤ smallEnd radix n k count B := by
        simpa only [Nat.mul_assoc] using table_before_cofactor radix n k count B
      exact (small_words_preserved onLeft radix n k p count queries lambda K L R B tc tt
        (productEnd n k B) (count*k*k) (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row col j)
        f c t z hc ht hz he hi).trans (hf.values row hrow col hcol j hj)
  · fft_as_aux_lemma =>
      intro row hrow col hcol
      have hi:=product_index_lt onLeft n k row col hrow hcol
      have he : B+2*(k*n) ≤ smallEnd radix n k count B := by
        simpa only [Nat.mul_assoc] using product_end_before_smallEnd radix n k count B
      exact (small_words_preserved onLeft radix n k p count queries lambda K L R B tc tt B (k*n)
        (row*NLAFFTClientResolventQueryProductProgram.productCols onLeft n k+col) f c t z hc ht hz he hi).trans
          (hf.products row hrow col hcol)
  · fft_as_aux_lemma =>
      intro j hj
      exact (small_words_preserved onLeft radix n k p count queries lambda K L R B tc tt
        (p0Base n k count (productEnd n k B)) count j f c t z hc ht hz
        (p0_end_before_smallEnd radix n k count B) hj).trans (hf.denominators j hj)
  · fft_as_aux_lemma =>
      exact memory_final onLeft radix n k p count queries lambda K L R B tf tc tt s f c t z hf hc ht hz
  · fft_as_aux_lemma =>
      intro i hi
      exact (hz.indices i hi).trans ((ht.indices i hi).trans ((hc.indices i hi).trans (hf.indices i hi)))
  · fft_as_aux_lemma =>
      intro i hi
      exact (congrFun hz.reals i).trans ((ht.reals i hi).trans ((hc.reals i hi).trans (hf.reals i hi)))
  · fft_as_aux_lemma =>
      have htf:=hf.clock
      have htc:=hc.clock
      have htt:=ht.clock
      unfold NLAFFTClientResolventQueryCofactorProgram.clock
      omega
  
end NLAFFTClientResolventQueryCofactorRoot
