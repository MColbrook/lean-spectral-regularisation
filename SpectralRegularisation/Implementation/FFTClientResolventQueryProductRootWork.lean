module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryProductRootWork; original source SHA256
b2595e648f71bcef719ab8a303b4699d5a2eeb54963c275e39308680978038ea. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryProductAlgebraWork
public import SpectralRegularisation.Implementation.FFTClientResolventQueryProductFramesWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryTableRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryProductRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientReferenceCauchyQueryLayout
open NLAFFTClientResolventQueryProductProgram NLAFFTClientResolventQueryProductCalls
open NLAFFTClientResolventQueryProductData NLAFFTClientResolventQueryProductProduct
open NLAFFTClientResolventQueryProductAlgebra NLAFFTClientResolventQueryProductFrames
open NLAGeneralRectangularProductWords

structure Output (onLeft : Bool) (radix n k p count queries lambda K L R B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (productTableProgram onLeft radix) ticks initial=some final
  halted : Halted (productTableProgram onLeft radix) final
  queryCount : final.indices 0=count
  size : final.indices 1=k
  table : final.indices 15=productEnd n k B
  valueBase : final.indices 16=evaluationBase n k count (productEnd n k B)
  frontier : final.indices 17=tableEnd radix n k count B
  peak : final.indices 18=tableEnd radix n k count B
  values : ∀row,row<k → ∀column,column<k → ∀j,j<count →
    readComplex final.memory (productEnd n k B)
      (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j)=
        pencilValue onLeft n k p queries lambda K L R row column j initial.memory
  products : ∀row,row<productRows onLeft n k → ∀col,col<productCols onLeft n k →
    readComplex final.memory B (row*productCols onLeft n k+col)=
      entryValue initial.memory (productCols onLeft n k) p K L row col
  denominators : ∀j,j<count →
    readComplex final.memory (p0Base n k count (productEnd n k B)) j=
      (NLAPolynomialInterpolationAlgebra.pointProduct n
        (readComplex initial.memory lambda)).eval (readComplex initial.memory queries j)
  memory : ∀x,x<B ∨ tableEnd radix n k count B≤ x → final.memory x=initial.memory x
  indices : ∀i,47700≤ i → final.indices i=initial.indices i
  reals : ∀i,32≤ i → final.registers i=initial.registers i
  clock : ticks≤ NLAFFTClientResolventQueryProductProgram.clock onLeft radix n k p count queries

theorem productTableProgram_correct (onLeft : Bool)
    (radix n k p count queries lambda K L R B : ℕ) (hRadix : 32≤ radix)
    (s : MachineState) (hp : s.pc=0)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hinner : s.indices 47608=p) (hcount : s.indices 47609=count)
    (hqueries : s.indices 47610=queries)
    (hLambda : lambda+2*n≤ B) (hKs : K+2*productRows onLeft n k*p≤ B)
    (hLs : L+2*p*productCols onLeft n k≤ B) (hRs : R+2*n*k≤ B)
    (hQueries : queries+2*count≤ B)
    (hAway : ∀j,j<count → ∀i,i<n →
      readComplex s.memory queries j≠readComplex s.memory lambda i) :
    ∃ticks final,Output onLeft radix n k p count queries lambda K L R B ticks s final := by
  obtain ⟨product,hp0⟩:=product_prefix onLeft radix n k p count queries lambda K L R B
    s hp hn hk hlambda hK hL hR hB hinner hcount hqueries hKs hLs
  let args:=prepared onLeft radix 2 3 (tableAssignments onLeft) product
  have hargs:=table_arguments onLeft radix n k p count queries lambda K L R B
    product hp0.cache hp0.frontier
  rcases hargs with ⟨hCache,hNArg,hKArg,hLambdaArg,hLeftArg,hRightArg,hBArg,
    hSaved,hCountArg,hQueryArg⟩
  have hSetup : execute (productTableProgram onLeft radix) 10 product=some args :=
    setup_execution onLeft radix 2 3 (tableAssignments onLeft) (by decide) rfl
      product hp0.pc
  let start : MachineState:={args with pc:=0}
  have hMem : start.memory=product.memory :=
    prepared_memory onLeft radix 2 3 (tableAssignments onLeft) product
  have hPrefix : ∀x,x<B → product.memory x=s.memory x :=
    fun x hx=>hp0.memory x (Or.inl hx)
  have hLambdaWord : ∀i,i<n →
      readComplex start.memory lambda i=readComplex s.memory lambda i := by
    intro i hi
    rw [hMem]
    exact read_prefix _ _ B _ _ hPrefix (by omega)
  have hQueryWord : ∀j,j<count →
      readComplex start.memory queries j=readComplex s.memory queries j := by
    intro j hj
    rw [hMem]
    exact read_prefix _ _ B _ _ hPrefix (by omega)
  have hAwayStart : ∀j,j<count → ∀i,i<n →
      readComplex start.memory queries j≠readComplex start.memory lambda i := by
    intro j hj i hi
    rw [hQueryWord j hj,hLambdaWord i hi]
    exact hAway j hj i hi
  have hBT : B≤ productEnd n k B := productEnd_ge n k B
  obtain ⟨tt,result,ht⟩:=NLAFFTClientReferenceCauchyQueryTableRoot.tableProgram_correct
    radix n k count queries lambda (if onLeft then B else R)
      (if onLeft then R else B) (productEnd n k B) hRadix start rfl
      hNArg hKArg hCountArg hQueryArg hLambdaArg hLeftArg hRightArg hBArg
      (hLambda.trans hBT) (left_source_after_product onLeft n k R B hRs)
      (right_source_after_product onLeft n k R B hRs) (hQueries.trans hBT) hAwayStart
  let final:=callResult onLeft radix 3 4 result
  have hCall : execute (productTableProgram onLeft radix) (tt+1) args=some final :=
    execute_call onLeft radix 3 4 (NLAFFTClientReferenceCauchyQueryTableProgram.tableProgram radix)
      (by decide) rfl args result
      (prepared_pc onLeft radix 2 3 (tableAssignments onLeft) product) tt ht.execution ht.halted
  have hPoly : NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex start.memory lambda)=
      NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex s.memory lambda) := by
    unfold NLAPolynomialInterpolationAlgebra.pointProduct
    apply Finset.prod_congr rfl
    intro i hi
    rw [hLambdaWord i (Finset.mem_range.mp hi)]
  have hPeak : productEnd n k B≤ tableEnd radix n k count B :=
    tableEnd_ge_productEnd radix n k count B
  have hResultPrefix : ∀x,x<productEnd n k B → result.memory x=product.memory x := by
    intro x hx
    exact (ht.memory x (Or.inl hx)).trans (congrFun hMem x)
  refine ⟨productClock onLeft n k p+tt+20,final,?_,
    program_halted onLeft radix final rfl,ht.count,ht.size,ht.table,ht.valueBase,
    ht.frontier,ht.peak,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show productClock onLeft n k p+tt+20=
      (productClock onLeft n k p+9)+(10+(tt+1)) by omega,
      execute_add,hp0.execution,Option.bind_some,execute_add,hSetup,Option.bind_some]
    exact hCall
  · intro row hr column hc j hj
    change readComplex result.memory (productEnd n k B)
      (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j)=_
    rw [ht.values row hr column hc j hj,hMem]
    exact value_after_product_pencil onLeft radix n k p count queries lambda K L R B
      row column j s product hp0 hr hc hj hLambda hRs hQueries
  · intro row hr col hc
    change readComplex result.memory B (row*productCols onLeft n k+col)=_
    have hspan : 2*productRows onLeft n k*productCols onLeft n k=2*k*n := by
      simpa only [Nat.mul_assoc] using congrArg (fun t:ℕ=>2*t) (product_size onLeft n k)
    have hend : B+2*(row*productCols onLeft n k+col)+2≤ productEnd n k B := by
      simpa only [productEnd,hspan] using
        right_end B (productCols onLeft n k) (productRows onLeft n k) row col hr hc
    exact (read_prefix _ _ (productEnd n k B) _ _ hResultPrefix hend).trans
      (hp0.entries row hr col hc)
  · intro j hj
    change readComplex result.memory (p0Base n k count (productEnd n k B)) j=_
    rw [ht.denominators j hj,hPoly,hQueryWord j hj]
  · intro x hx
    have hxTable : x<productEnd n k B ∨ tableEnd radix n k count B≤ x := by omega
    have hxProduct : x<B ∨ productEnd n k B≤ x := by omega
    exact (ht.memory x hxTable).trans ((congrFun hMem x).trans (hp0.memory x hxProduct))
  · intro i hi
    exact (ht.indices i (by omega)).trans
      ((setting_high onLeft radix 2 3 (tableAssignments onLeft) product (Or.inr rfl) i hi).trans
        (hp0.indices i hi))
  · intro i hi
    exact (ht.reals i hi).trans
      ((congrFun (prepared_reals onLeft radix 2 3 (tableAssignments onLeft) product) i).trans
        (hp0.reals i (by omega)))
  · have h:=ht.clock
    unfold NLAFFTClientResolventQueryProductProgram.clock productClock
    omega

end NLAFFTClientResolventQueryProductRoot
