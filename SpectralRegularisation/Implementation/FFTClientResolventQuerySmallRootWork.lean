module

/- Proof packaging reuses the attributed Lean4.35.0 AsAuxLemma/Closure adapter from FFTClientReferenceCauchyPencilKSMatrixRootWork (Lean FRO2024, Joachim Breitner, Apache2.0). Dependent lets use zetaDelta=true; mkAuxTheorem kernel checks every generated ordinary proof. No native-execution trust, source/header/program or resource change. Zero repeated proof credit. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKSMatrixRootWork
/- Attributed actual arbitrary-query cofactor consumer port of ResolventQuerySmallRootWork;
original source SHA256 899ea2304f41defed04ad07a4ca262bc70ed80cf704945b1222e636e00219dea.
Actual polynomial calls use the verified fixed32 FFT backend. The internal compile-time
radix threshold is 32; every runtime dimension, independent rank, zero dimension, repeated
query, source span, Away premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQuerySmallFramesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQuerySmallRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientReferenceCauchyQueryLayout NLAFFTClientResolventQueryProductFrames
open NLAFFTClientResolventQueryProductAlgebra NLAGeneralRectangularProductWords
open NLAFFTClientResolventQuerySmallProgram NLAFFTClientResolventQuerySmallCalls
open NLAFFTClientResolventQuerySmallFrames

theorem callResult_memory (onLeft : Bool) (radix b next : Nat) (s : MachineState) :
    (callResult onLeft radix b next s).memory=s.memory := rfl

structure Output (onLeft : Bool) (radix n k p count queries lambda K L R B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (matrixProgram onLeft radix) ticks initial=some final
  halted : Halted (matrixProgram onLeft radix) final
  queryCount : final.indices 0=count
  size : final.indices 1=k
  table : final.indices 15=productEnd n k B
  valueBase : final.indices 16=evaluationBase n k count (productEnd n k B)
  frontier : final.indices 17=tableEnd radix n k count B+2*count
  peak : final.indices 18=tableEnd radix n k count B+2*count
  values : ∀row, row < k → ∀column, column < k → ∀j, j < count →
    readComplex final.memory (productEnd n k B)
      (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j)=
        (if row=column then 1 else 0)-pencilValue onLeft n k p queries lambda K L R row column j initial.memory
  products : ∀row, row < NLAFFTClientResolventQueryProductProgram.productRows onLeft n k →
    ∀column, column < NLAFFTClientResolventQueryProductProgram.productCols onLeft n k →
    readComplex final.memory B (row*NLAFFTClientResolventQueryProductProgram.productCols onLeft n k+column)=
      entryValue initial.memory (NLAFFTClientResolventQueryProductProgram.productCols onLeft n k) p K L row column
  denominators : ∀j, j < count →
    readComplex final.memory (p0Base n k count (productEnd n k B)) j=
      (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex initial.memory lambda)).eval
        (readComplex initial.memory queries j)
  memory : ∀x, x < B ∨ tableEnd radix n k count B+2*count≤x →
    final.memory x=initial.memory x
  indices : ∀i,48200≤ i → final.indices i=initial.indices i
  reals : ∀i,32≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientResolventQuerySmallProgram.clock onLeft radix n k p count queries

theorem matrixProgram_correct (onLeft : Bool) (radix n k p count queries lambda K L R B : ℕ) (hRadix : 32≤radix)
    (s : MachineState) (hp : s.pc=0)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hinner : s.indices 47608=p) (hcount : s.indices 47609=count)
    (hqueries : s.indices 47610=queries)
    (hLambda : lambda+2*n≤B) (hKs : K+2*NLAFFTClientResolventQueryProductProgram.productRows onLeft n k*p≤B)
    (hLs : L+2*p*NLAFFTClientResolventQueryProductProgram.productCols onLeft n k≤B) (hRs : R+2*n*k≤B)
    (hQueries : queries+2*count≤B)
    (hAway : ∀j,j<count → ∀i,i<n → readComplex s.memory queries j≠readComplex s.memory lambda i) :
    ∃ticks final,Output onLeft radix n k p count queries lambda K L R B ticks s final := by
  obtain ⟨tk,tab,ht⟩:=NLAFFTClientResolventQueryProductRoot.productTableProgram_correct onLeft
    radix n k p count queries lambda K L R B hRadix {s with pc:=0} rfl hn hk hlambda hK hL hR hB hinner hcount hqueries
    hLambda hKs hLs hRs hQueries hAway
  let afterTable:=callResult onLeft radix 0 1 tab
  have hTable : execute (matrixProgram onLeft radix) (tk+1) s=some afterTable := by
    fft_as_aux_lemma =>
      exact (execute_call onLeft radix 0 1 (NLAFFTClientResolventQueryProductProgram.productTableProgram onLeft radix)
          (by decide) rfl s tab (by simpa [address] using hp) tk ht.execution ht.halted)
  let args:=prepared onLeft radix 1 2 batchAssignments afterTable
  have hArgs:=batch_arguments onLeft radix (count) k (productEnd n k B)
    (tableEnd radix n k count B) (evaluationBase n k count (productEnd n k B)) afterTable
    ht.queryCount ht.size ht.table ht.frontier ht.valueBase
  have hSetup : execute (matrixProgram onLeft radix) 7 afterTable=some args := by
    fft_as_aux_lemma =>
      exact (setup_execution onLeft radix 1 2 batchAssignments (by decide) rfl afterTable rfl)
  let start : MachineState:={args with pc:=0}
  have hMemArgs : start.memory=tab.memory := by
    fft_as_aux_lemma =>
      exact (prepared_memory onLeft radix 1 2 batchAssignments afterTable)
  obtain ⟨tb,res,he,hBound,hh,hpc,h0,h1,h15,h16,h17,h18,hw,hm,hi,hr⟩:=
    NLAFFTClientBatchIdentityMinusRoot.batchProgram_correct (count) k
      (productEnd n k B) (tableEnd radix n k count B) start rfl
      hArgs.1 hArgs.2.1 hArgs.2.2.1 hArgs.2.2.2.1 (NLAFFTClientResolventQuerySmallFrames.tableEnd_gap radix n k count B)
  let done:=callResult onLeft radix 2 3 res
  have hBatch : execute (matrixProgram onLeft radix) (tb+1) args=some done := by
    fft_as_aux_lemma =>
      exact (execute_call onLeft radix 2 3 NLAFFTClientBatchIdentityMinusProgram.batchProgram
          (by decide) rfl args res (prepared_pc onLeft radix 1 2 batchAssignments afterTable) tb he hh)
  have hE : done.indices 48100=evaluationBase n k count (productEnd n k B) := by
    fft_as_aux_lemma =>
      exact ((hi 48100 (by decide)).trans hArgs.2.2.2.2.1)
  have hZero : done.indices 48190=0 := by
    fft_as_aux_lemma =>
      exact ((hi 48190 (by decide)).trans hArgs.2.2.2.2.2)
  let final:=prepared onLeft radix 3 4 returnAssignments done
  have hReturn : execute (matrixProgram onLeft radix) 2 done=some final := by
    fft_as_aux_lemma =>
      exact (setup_execution onLeft radix 3 4 returnAssignments (by decide) rfl done rfl)
  have hRet:=return_indices onLeft radix _ done hE hZero
  have hMemDone : done.memory=res.memory := by
    fft_as_aux_lemma =>
      exact (callResult_memory onLeft radix 2 3 res)
  have hMemFinal : final.memory=res.memory := by
    fft_as_aux_lemma =>
      exact ((prepared_memory onLeft radix 3 4 returnAssignments done).trans hMemDone)
  have hAT : productEnd n k B≤tableEnd radix n k count B:= by
    fft_as_aux_lemma =>
      exact (tableEnd_ge_productEnd radix n k count B)
  have hBT : B≤productEnd n k B:= by
    fft_as_aux_lemma =>
      exact (productEnd_ge n k B)
  have hTableSpan : productEnd n k B+2*count*k*k≤ tableEnd radix n k count B := by
    fft_as_aux_lemma =>
      exact (NLAFFTClientResolventQueryProductFrames.tableEnd_gap radix n k count B)
  have hPrefix : ∀x,x < productEnd n k B → res.memory x=tab.memory x := by
    fft_as_aux_lemma =>
      intro x hx
      exact (hm x ⟨Or.inl hx,Or.inl (by omega)⟩).trans (congrFun hMemArgs x)
  refine ⟨tk+tb+11,final,?_,program_halted onLeft radix final
      (prepared_pc onLeft radix 3 4 returnAssignments done),
    (hRet.2 0 (by decide)).trans h0,(hRet.2 1 (by decide)).trans h1,
    (hRet.2 15 (by decide)).trans h15,hRet.1,
    (hRet.2 17 (by decide)).trans h17,(hRet.2 18 (by decide)).trans h18,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · fft_as_aux_lemma =>
      rw [show tk+tb+11=(tk+1)+(7+((tb+1)+2)) by omega,
        execute_add,hTable,Option.bind_some,execute_add,hSetup,Option.bind_some,
        execute_add,hBatch,Option.bind_some]
      exact hReturn
  · fft_as_aux_lemma =>
      intro row hrow col hcol j hj
      rw [hMemFinal,hw row hrow col hcol j hj,hMemArgs,ht.values row hrow col hcol j hj]
  · fft_as_aux_lemma =>
      intro row hrow col hcol
      rw [hMemFinal]
      have hspan : 2*NLAFFTClientResolventQueryProductProgram.productRows onLeft n k*
          NLAFFTClientResolventQueryProductProgram.productCols onLeft n k=2*k*n := by
        simpa only [Nat.mul_assoc] using congrArg (fun t:ℕ=>2*t)
          (NLAFFTClientResolventQueryProductProgram.product_size onLeft n k)
      have hend : B+2*(row*NLAFFTClientResolventQueryProductProgram.productCols onLeft n k+col)+2≤
          productEnd n k B := by
        simpa only [productEnd,hspan] using right_end B
          (NLAFFTClientResolventQueryProductProgram.productCols onLeft n k)
          (NLAFFTClientResolventQueryProductProgram.productRows onLeft n k) row col hrow hcol
      exact (read_prefix _ _ (productEnd n k B) B
        (row*NLAFFTClientResolventQueryProductProgram.productCols onLeft n k+col) hPrefix hend).trans
          (ht.products row hrow col hcol)
  · fft_as_aux_lemma =>
      intro j hj
      rw [hMemFinal]
      have hp0:=p0_preserved n k count (productEnd n k B) (tableEnd radix n k count B)
        res.memory start.memory (p0End_before_tableEnd radix n k count B) hm j hj
      rw [hp0,hMemArgs]
      exact ht.denominators j hj
  · fft_as_aux_lemma =>
      intro x hx
      rw [hMemFinal]
      have hxBoth : (x < productEnd n k B ∨ productEnd n k B+2*count*k*k≤x) ∧
          (x < tableEnd radix n k count B ∨ tableEnd radix n k count B+2*count≤x) := by
        rcases hx with hb|ha
        · exact ⟨Or.inl (by omega),Or.inl (by omega)⟩
        · exact ⟨Or.inr (by omega),Or.inr ha⟩
      have hxOld : x < B ∨ tableEnd radix n k count B≤x := by omega
      exact (hm x hxBoth).trans ((congrFun hMemArgs x).trans (ht.memory x hxOld))
  · fft_as_aux_lemma =>
      intro i hri
      exact (setting_high onLeft radix 3 4 returnAssignments done (Or.inr rfl) i hri).trans
        ((hi i (by omega)).trans
          ((setting_high onLeft radix 1 2 batchAssignments afterTable (Or.inl rfl) i hri).trans
            (ht.indices i (by omega))))
  · fft_as_aux_lemma =>
      intro i hri
      exact (congrFun (prepared_reals onLeft radix 3 4 returnAssignments done) i).trans
        ((hr i hri).trans
          ((congrFun (prepared_reals onLeft radix 1 2 batchAssignments afterTable) i).trans
            (ht.reals i hri)))
  · fft_as_aux_lemma =>
      have htk:=ht.clock
      unfold NLAFFTClientResolventQuerySmallProgram.clock
      omega
  
end NLAFFTClientResolventQuerySmallRoot
