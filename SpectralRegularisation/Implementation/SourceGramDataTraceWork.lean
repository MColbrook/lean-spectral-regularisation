module

public import SpectralRegularisation.Implementation.SourceGramPreparationWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramDataTrace
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceGramLayout NLASourceGramAllocation NLASourceGramProgram NLASourceGramSetup
  NLASourceGramCallTools NLASourceGramPreparation NLASourceGramPrefix NLASourceGramGenerators
  NLARectangularCropRoot NLAStructuredInverseRawInput NLASourceAuxiliaryNodeValues
  NLASourceStructuredGramAlgebra NLAStructuredNodeExtensionValues
open scoped ComplexConjugate ComplexOrder

/-- Whole ordinary-input Gram execution. The only matrix promises are
invertibility of the stored Y and its original low-width displacement.
Every auxiliary table, adjoint, thin generator and Gram entry is computed. -/
theorem gram_data_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w y u v anchor : ℕ) (s : MachineState) (h : Inputs n w y u v anchor s)
    (hUnit : IsUnit (readRect s.memory y n n))
    (hDisp : diagonal (realNodes (auxiliary n 8))*readRect s.memory y n n-
      readRect s.memory y n n*diagonal (realNodes (auxiliary n 12))=
        readRect s.memory u n w*readRect s.memory v w n) :
    ∃ ticks final, ChainExecution (sources scheme) s ticks final ∧ ticks ≤ clock q R n w y u v anchor ∧
      readRect final.memory (NLASourceGramLayout.gram n w y u v anchor) n n=(readRect s.memory y n n)ᴴ*readRect s.memory y n n ∧
      readRect final.memory (adjointY n w y u v anchor) n n=(readRect s.memory y n n)ᴴ ∧
      nodeList final.memory (leftNodes n w y u v anchor) n=realNodes (auxiliary n 8) ∧
      nodeList final.memory (rightNodes n w y u v anchor) n=realNodes (auxiliary n 12) ∧
      readRect final.memory (adjointU n w y u v anchor) w n=(readRect s.memory u n w)ᴴ ∧
      readRect final.memory (negativeAdjointV n w y u v anchor) n w= -(readRect s.memory v w n)ᴴ ∧
      RawInput n (w+w) (NLASourceGramLayout.gram n w y u v anchor) (generatorLeft n w y u v anchor)
        (generatorRight n w y u v anchor) (rightNodes n w y u v anchor) final.memory ∧
      Caches n w y u v anchor final ∧
      (∀ x<base n w y u v anchor, final.memory x=s.memory x) ∧
      (∀ i, 8050 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨tPrepare,prepared,hePrepare,htPrepare,hLeft,hRight,hAdjY,hAdjU,hUG,hVG,hNegAdj,hCache,hmPrepare,hiPrepare,hrPrepare⟩ :=
    preparation_trace scheme hq n w y u v anchor s h
  let ready := run productArguments {prepared with pc:=0}
  let d := productData n w y u v anchor
  have hMem : ready.memory=prepared.memory := run_memory productArguments {prepared with pc:=0}
  have hYValue : readRect ready.memory y n n=readRect s.memory y n n := by
    rw [hMem]
    exact readRect_prefix s.memory prepared.memory _ _ _ _ (raw_ends n w y u v anchor).1 hmPrepare
  have hUValue : readRect ready.memory u n w=readRect s.memory u n w := by
    rw [hMem]
    exact readRect_prefix s.memory prepared.memory _ _ _ _ (raw_ends n w y u v anchor).2.1 hmPrepare
  have hVValue : readRect ready.memory v w n=readRect s.memory v w n := by
    rw [hMem]
    apply readRect_prefix s.memory prepared.memory _ _ _ _ _ hmPrepare
    convert (raw_ends n w y u v anchor).2.2.1 using 1 <;> ring
  have hNodes : nodeList ready.memory (rightNodes n w y u v anchor) n=realNodes (auxiliary n 12) := by
    rw [hMem,hRight]
  have hA : diagonal (fun i : Fin d.n => NLANodewiseQuotient.complexWord ready.memory (d.nodeA+2*i.val))*
      readRect ready.memory d.a d.n d.n-readRect ready.memory d.a d.n d.n*diagonal (realNodes (auxiliary d.n 8))=
        readRect ready.memory d.ua d.n d.w*readRect ready.memory d.va d.w d.n := by
    change diagonal (nodeList ready.memory (rightNodes n w y u v anchor) n)*
      readRect ready.memory (adjointY n w y u v anchor) n n-
      readRect ready.memory (adjointY n w y u v anchor) n n*diagonal (realNodes (auxiliary n 8))=
      readRect ready.memory (negativeAdjointV n w y u v anchor) n w*
        readRect ready.memory (adjointU n w y u v anchor) w n
    rw [hNodes,hMem,hAdjY,hNegAdj,hAdjU]
    exact adjoint_displacement (auxiliary n 8) (auxiliary n 12) _ _ _ hDisp
  have hB : diagonal (realNodes (auxiliary d.n 8))*readRect ready.memory d.b d.n d.n-
      readRect ready.memory d.b d.n d.n*diagonal (fun j : Fin d.n => NLANodewiseQuotient.complexWord ready.memory (d.nodeC+2*j.val))=
        readRect ready.memory d.ub d.n d.w*readRect ready.memory d.vb d.w d.n := by
    change diagonal (realNodes (auxiliary n 8))*readRect ready.memory y n n-
      readRect ready.memory y n n*diagonal (nodeList ready.memory (rightNodes n w y u v anchor) n)=
        readRect ready.memory u n w*readRect ready.memory v w n
    rw [hNodes,hYValue,hUValue,hVValue]
    exact hDisp
  have hAligned : ∀ i j : Fin d.n,
      NLANodewiseQuotient.complexWord ready.memory (d.nodeA+2*i.val)=
      NLANodewiseQuotient.complexWord ready.memory (d.nodeC+2*j.val) → i=j := by
    change Function.Injective (nodeList ready.memory (rightNodes n w y u v anchor) n)
    rw [hNodes]
    exact complex_auxiliary_injective n 12
  have hSeparated : NLAStoredStructuredProductCompletionCall.OutputSeparated d := by
    constructor <;> right
    all_goals dsimp [d,productData,NLASourceGramLayout.gram,negativeAdjointV,generatorRight,generatorLeft,stacked,negativeV,thinProduct,adjointU,adjointY,rightNodes]
    all_goals omega
  have hArgs := product_inputs n w y u v anchor {prepared with pc:=0} (reset_cache _ _ _ _ _ _ prepared hCache)
  obtain ⟨tProduct,final,heProduct,hhProduct,_,htProduct,hProduct,_,hmProduct,hiProduct,hrProduct⟩ :=
    NLAStoredStructuredProductClient.structuredProductProgram_mul scheme hq d {ready with pc:=0} rfl
      ⟨hArgs.n_eq,hArgs.w_eq,hArgs.a_eq,hArgs.b_eq,hArgs.ua_eq,hArgs.va_eq,hArgs.ub_eq,hArgs.vb_eq,
        hArgs.nodeA_eq,hArgs.nodeC_eq,hArgs.output_eq⟩ hSeparated (diagonal (realNodes (auxiliary n 8))) hA hB hAligned
  have hFresh : NLASourceGramLayout.gram n w y u v anchor ≤ NLAStoredStructuredProductProgram.freshBase d := by
    dsimp [NLAStoredStructuredProductProgram.freshBase,d,productData]
    omega
  have hmFinal (x : ℕ) (hx : x<NLASourceGramLayout.gram n w y u v anchor) : final.memory x=prepared.memory x :=
    (hmProduct x (Or.inl hx) (Or.inl (by omega))).trans (congrFun hMem x)
  have hBounds : rightNodes n w y u v anchor+2*n ≤ NLASourceGramLayout.gram n w y u v anchor ∧
      adjointY n w y u v anchor+2*n*n ≤ NLASourceGramLayout.gram n w y u v anchor ∧
      generatorLeft n w y u v anchor+2*n*(w+w) ≤ NLASourceGramLayout.gram n w y u v anchor ∧
      generatorRight n w y u v anchor+2*(w+w)*n ≤ NLASourceGramLayout.gram n w y u v anchor ∧
      base n w y u v anchor ≤ NLASourceGramLayout.gram n w y u v anchor := by
    dsimp [NLASourceGramLayout.gram,negativeAdjointV,generatorRight,generatorLeft,stacked,negativeV,thinProduct,adjointU,adjointY,rightNodes,leftNodes]
    constructor
    · omega
    constructor
    · omega
    constructor
    · nlinarith
    constructor <;> nlinarith
  have hG : readRect final.memory (NLASourceGramLayout.gram n w y u v anchor) n n=
      (readRect s.memory y n n)ᴴ*readRect s.memory y n n := by
    have hProduct' : readRect final.memory (NLASourceGramLayout.gram n w y u v anchor) n n=
        readRect ready.memory (adjointY n w y u v anchor) n n*readRect ready.memory y n n := hProduct
    rw [hYValue,hMem,hAdjY] at hProduct'
    exact hProduct'
  have hFinalNodes : nodeList final.memory (rightNodes n w y u v anchor) n=realNodes (auxiliary n 12) := by
    rw [nodeList_prefix prepared.memory final.memory _ _ _ hBounds.1 hmFinal,hRight]
  have hFinalUG : readRect final.memory (generatorLeft n w y u v anchor) n (w+w)=
      leftGenerator ((readRect s.memory u n w)ᴴ*readRect s.memory y n n) (readRect s.memory v w n) := by
    rw [readRect_prefix prepared.memory final.memory _ _ _ _ hBounds.2.2.1 hmFinal,hUG]
  have hFinalVG : readRect final.memory (generatorRight n w y u v anchor) (w+w) n=
      rightGenerator ((readRect s.memory u n w)ᴴ*readRect s.memory y n n) (readRect s.memory v w n) := by
    rw [readRect_prefix prepared.memory final.memory _ _ _ _ hBounds.2.2.2.1 hmFinal,hVG]
  have hSavedBounds : adjointU n w y u v anchor+2*w*n ≤ NLASourceGramLayout.gram n w y u v anchor ∧
      negativeAdjointV n w y u v anchor+2*n*w ≤ NLASourceGramLayout.gram n w y u v anchor ∧
      leftNodes n w y u v anchor+2*n ≤ NLASourceGramLayout.gram n w y u v anchor := by
    dsimp [NLASourceGramLayout.gram,negativeAdjointV,generatorRight,generatorLeft,stacked,negativeV,thinProduct,adjointU,adjointY,rightNodes]
    constructor
    · nlinarith
    constructor <;> omega
  have hASaved : nodeList final.memory (leftNodes n w y u v anchor) n=realNodes (auxiliary n 8) := by
    rw [nodeList_prefix prepared.memory final.memory _ _ _ hSavedBounds.2.2 hmFinal,hLeft]
  have hUSaved : readRect final.memory (adjointU n w y u v anchor) w n=(readRect s.memory u n w)ᴴ := by
    rw [readRect_prefix prepared.memory final.memory _ _ _ _ hSavedBounds.1 hmFinal,hAdjU]
  have hVSaved : readRect final.memory (negativeAdjointV n w y u v anchor) n w= -(readRect s.memory v w n)ᴴ := by
    rw [readRect_prefix prepared.memory final.memory _ _ _ _ hSavedBounds.2.1 hmFinal,hNegAdj]
  have hRaw : RawInput n (w+w) (NLASourceGramLayout.gram n w y u v anchor) (generatorLeft n w y u v anchor)
      (generatorRight n w y u v anchor) (rightNodes n w y u v anchor) final.memory := by
    constructor
    · rw [hG]
      exact NLAPositiveGramSchur.gram_posDef _ hUnit
    · rw [hG,hFinalNodes,hFinalUG,hFinalVG]
      exact gram_displacement (auxiliary n 8) (auxiliary n 12) _ _ _ hDisp
    · rw [hFinalNodes]
      exact complex_auxiliary_injective n 12
    · rw [hFinalNodes]
      exact auxiliary_norm_bound n 12 (by norm_num) (by norm_num)
  have hPair := pair_trace productArguments _ prepared final tProduct heProduct hhProduct
  have hAll := NLAMatrixLinearForms.chainExecution_append hePrepare hPair
  have hMember : productArguments∈argumentLists := by simp [argumentLists]
  refine ⟨tPrepare+(productArguments.length+tProduct+2),final,hAll,?_,hG,?_,hASaved,hFinalNodes,hUSaved,hVSaved,hRaw,
    pair_cache productArguments hMember _ _ _ _ _ _ prepared final hCache (by intro i hi;exact hiProduct i (by omega)),?_,?_,?_⟩
  · dsimp [clock,prefixClock,generatorClock] at *
    change tProduct ≤ NLAStoredStructuredProductProgram.productClock q R (productData n w y u v anchor) at htProduct
    simp only [productArguments,List.length_cons,List.length_nil] at *
    omega
  · rw [readRect_prefix prepared.memory final.memory _ _ _ _ hBounds.2.1 hmFinal,hAdjY]
  · intro x hx
    exact (hmFinal x (by omega)).trans (hmPrepare x hx)
  · intro i hi
    exact ((pair_index_frame productArguments hMember prepared final (by intro j hj;exact hiProduct j (by omega))) i hi).trans (hiPrepare i hi)
  · intro i hi
    exact ((pair_real_frame productArguments prepared final (by intro j hj;exact hrProduct j hj)) i hi).trans (hrPrepare i hi)

end NLASourceGramDataTrace
