module

/- Attributed higher-client port of ReferenceCauchyPencilKTableRootWork; original guarded
source SHA256 c2d551a6c14c73a6c89fe18826feba5f867297c59b3eae525513c6039e5b17f3. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKTableAlgebraWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKTableFramesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilKTableRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAReferenceCauchyPencilLayout
open NLAFFTClientReferenceCauchyPencilKTableProgram NLAFFTClientReferenceCauchyPencilKTableCalls
open NLAFFTClientReferenceCauchyPencilKTableData NLAFFTClientReferenceCauchyPencilKTableProduct
open NLAFFTClientReferenceCauchyPencilKTableAlgebra NLAFFTClientReferenceCauchyPencilKTableFrames
open NLAOrdinaryRectangularProductWords

structure Output (radix n k lambda K L R B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (kTableProgram radix) ticks initial=some final
  halted : Halted (kTableProgram radix) final
  count : final.indices 0=samples n
  size : final.indices 1=k
  table : final.indices 15=productEnd n k B
  valueBase : final.indices 16=evaluationBase n k (productEnd n k B)
  frontier : final.indices 17=tableEnd radix n k B
  peak : final.indices 18=tableEnd radix n k B
  values : ∀row, row < k → ∀column, column < k → ∀j, j < samples n →
    readComplex final.memory (productEnd n k B)
      (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j)=
        ksValue n k lambda K L R row column j initial.memory
  products : ∀row, row < k → ∀column, column < n →
    readComplex final.memory B (row*n+column)=
      entryValue initial.memory n k K L row column
  denominators : ∀j, j < samples n →
    readComplex final.memory (p0Base n k (productEnd n k B)) j=
      (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex initial.memory lambda)).eval
        (NLAScalarCauchyExternalNodes.point (samples n) j)
  memory : ∀x, x < B ∨ tableEnd radix n k B≤x → final.memory x=initial.memory x
  indices : ∀i,47700≤ i → final.indices i=initial.indices i
  reals : ∀i,32≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientReferenceCauchyPencilKTableProgram.clock radix n k

theorem kTableProgram_correct (radix n k lambda K L R B : ℕ) (hRadix : 32≤radix)
    (s : MachineState) (hp : s.pc=0)
    (hn : s.indices 47600=n) (hk : s.indices 47601=k)
    (hlambda : s.indices 47602=lambda) (hK : s.indices 47603=K)
    (hL : s.indices 47604=L) (hR : s.indices 47605=R) (hB : s.indices 47606=B)
    (hLambda : lambda+2*n≤B) (hKs : K+2*k*k≤B)
    (hLs : L+2*k*n≤B) (hRs : R+2*n*k≤B)
    (hNorm : ∀i, i < n → ‖readComplex s.memory lambda i‖≤2) :
    ∃ticks final,Output radix n k lambda K L R B ticks s final := by
  obtain ⟨product,hp0⟩:=product_prefix radix n k lambda K L R B s hp
    hn hk hlambda hK hL hR hB hKs hLs
  let args:=prepared radix 2 3 tableAssignments product
  have hargs:=table_arguments radix n k lambda K L R B product hp0.cache hp0.frontier
  have hSetup : execute (kTableProgram radix) 8 product=some args :=
    setup_execution radix 2 3 tableAssignments (by decide) rfl product hp0.pc
  let start : MachineState:={args with pc:=0}
  have hMem : start.memory=product.memory:=prepared_memory radix 2 3 tableAssignments product
  have hSourcePrefix : ∀x, x < B → product.memory x=s.memory x :=
    fun x hx=>hp0.memory x (Or.inl hx)
  have hLambdaWord : ∀i, i < n →
      readComplex start.memory lambda i=readComplex s.memory lambda i := by
    intro i hi
    rw [hMem]
    exact read_prefix _ _ B _ _ hSourcePrefix (by omega)
  have hNormStart : ∀i, i < n → ‖readComplex start.memory lambda i‖≤2 := by
    intro i hi;rw [hLambdaWord i hi];exact hNorm i hi
  have hBT : B≤B+2*k*n:=by omega
  obtain ⟨tt,result,ht⟩:=NLAFFTClientReferenceCauchyPencilTableRoot.tableProgram_correct
    radix n k lambda B R (B+2*k*n) hRadix start rfl
    hargs.2.1 hargs.2.2.1 hargs.2.2.2.1 hargs.2.2.2.2.1
    hargs.2.2.2.2.2.1 hargs.2.2.2.2.2.2.1
    (by omega) (by omega) (by nlinarith) hNormStart
  let final:=callResult radix 3 4 result
  have hCall : execute (kTableProgram radix) (tt+1) args=some final :=
    execute_call radix 3 4 (NLAFFTClientReferenceCauchyPencilTableProgram.tableProgram radix)
      (by decide) rfl args result (prepared_pc radix 2 3 tableAssignments product)
      tt ht.execution ht.halted
  have hPoly : NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex start.memory lambda)=
      NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex s.memory lambda) := by
    unfold NLAPolynomialInterpolationAlgebra.pointProduct
    apply Finset.prod_congr rfl
    intro i hi
    rw [hLambdaWord i (Finset.mem_range.mp hi)]
  have hPeak : B+2*k*n≤tableEnd radix n k B :=
    tableEnd_ge_productEnd radix n k B
  have hResultPrefix : ∀x, x < B+2*k*n → result.memory x=product.memory x := by
    intro x hx
    exact (ht.memory x (Or.inl hx)).trans (congrFun hMem x)
  refine ⟨NLAFFTClientOrdinaryRectangularProductProgram.clock n k+tt+17,final,?_,
    program_halted radix final rfl,ht.count,ht.size,ht.table,ht.valueBase,
    ht.frontier,ht.peak,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show NLAFFTClientOrdinaryRectangularProductProgram.clock n k+tt+17=
      (NLAFFTClientOrdinaryRectangularProductProgram.clock n k+8)+(8+(tt+1)) by omega,
      execute_add,hp0.execution,Option.bind_some,
      execute_add,hSetup,Option.bind_some]
    exact hCall
  · intro row hr column hc j hj
    change readComplex result.memory (B+2*k*n)
      (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j)=_
    rw [ht.values row hr column hc j hj,hMem]
    exact value_after_product radix n k lambda K L R B row column j s product hp0
      hr hc hLambda hRs
  · intro row hr column hc
    change readComplex result.memory B (row*n+column)=_
    have hRead : readComplex result.memory B (row*n+column)=
        readComplex product.memory B (row*n+column) :=
      read_prefix _ _ (B+2*k*n) _ _ hResultPrefix (right_end B n k row column hr hc)
    exact hRead.trans (hp0.entries row hr column hc)
  · intro j hj
    change readComplex result.memory (p0Base n k (B+2*k*n)) j=_
    rw [ht.denominators j hj,hPoly]
  · intro x hx
    have hxTable : x < B+2*k*n ∨
        NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n (scratch n k (B+2*k*n))≤x := by
      rcases hx with h|h
      · exact Or.inl (by omega)
      · exact Or.inr h
    have hxProduct : x < B ∨ B+2*k*n≤x := by
      rcases hx with h|h
      · exact Or.inl h
      · exact Or.inr (by omega)
    exact (ht.memory x hxTable).trans ((congrFun hMem x).trans (hp0.memory x hxProduct))
  · intro i hi
    exact (ht.indices i (by omega)).trans
      ((setting_high radix 2 3 tableAssignments product (Or.inr rfl) i hi).trans
        (hp0.indices i hi))
  · intro i hi
    exact (ht.reals i hi).trans
      ((congrFun (prepared_reals radix 2 3 tableAssignments product) i).trans
        (hp0.reals i (by omega)))
  · have h:=ht.clock
    unfold NLAFFTClientReferenceCauchyPencilKTableProgram.clock
    omega

end NLAFFTClientReferenceCauchyPencilKTableRoot
