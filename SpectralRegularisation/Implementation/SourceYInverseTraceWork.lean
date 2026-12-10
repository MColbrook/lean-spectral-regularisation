module

public import SpectralRegularisation.Implementation.SourceYInversePreparationWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceYInverseTrace
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceYInverseProgram NLASourceRecoveryLayout NLASourceRecoveryCache
  NLAStructuredInverseRawInput NLARectangularCropRoot
  NLASourceStructuredGramAlgebra NLASourceAuxiliaryNodeValues
open scoped ComplexConjugate

/-- Actual ordinary-input recovery. The final multiplication is executed, with
both of its displacement premises derived from the original Y/U/V words.
The output replaces the original Y words; no prepared inverse is an input. -/
theorem inverse_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w y u v anchor : ℕ) (hw : 1 ≤ w) (s : MachineState)
    (h : NLASourceGramLayout.Inputs n w y u v anchor s)
    (hUnit : IsUnit (readRect s.memory y n n))
    (hDisp : diagonal (realNodes (auxiliary n 8))*readRect s.memory y n n-
      readRect s.memory y n n*diagonal (realNodes (auxiliary n 12))=
        readRect s.memory u n w*readRect s.memory v w n) :
    ∃ ticks final, ChainExecution (sources scheme) s ticks final ∧
      ticks ≤ clock q R n w y u v anchor ∧
      readRect final.memory y n n*readRect s.memory y n n=1 ∧
      readRect s.memory y n n*readRect final.memory y n n=1 ∧
      Caches n w y u v anchor final ∧
      (∀ x, x<NLASourceGramLayout.base n w y u v anchor →
        (x<anchor ∨ anchor+2*n*n ≤ x) → (x<y ∨ y+2*n*n ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 9300 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨tPrepare,prepared,hePrepare,htPrepare,hK,hYH,hA,hB,hInverseDisp,hAdjointDisp,hCache,hmPrepare,hiPrepare,hrPrepare⟩ :=
    NLASourceYInversePreparation.preparation_trace scheme hq n w y u v anchor hw s h hUnit hDisp
  let ready := run productArguments {prepared with pc:=0}
  let d := productData n w y u v anchor
  have hMem : ready.memory=prepared.memory := run_memory productArguments {prepared with pc:=0}
  have hLeftNodes : NLAStructuredNodeExtensionValues.nodeList ready.memory
      (NLASourceGramLayout.rightNodes n w y u v anchor) n=realNodes (auxiliary n 12) := by rw [hMem];exact hB
  have hRightNodes : NLAStructuredNodeExtensionValues.nodeList ready.memory
      (NLASourceGramLayout.leftNodes n w y u v anchor) n=realNodes (auxiliary n 8) := by rw [hMem];exact hA
  have hProductA : diagonal (fun i : Fin d.n => NLANodewiseQuotient.complexWord ready.memory (d.nodeA+2*i.val))*
      readRect ready.memory d.a d.n d.n-readRect ready.memory d.a d.n d.n*diagonal (realNodes (auxiliary d.n 12))=
      readRect ready.memory d.ua d.n d.w*readRect ready.memory d.va d.w d.n := by
    change diagonal (NLAStructuredNodeExtensionValues.nodeList ready.memory (NLASourceGramLayout.rightNodes n w y u v anchor) n)*
      readRect ready.memory anchor n n-readRect ready.memory anchor n n*diagonal (realNodes (auxiliary n 12))=_
    rw [hLeftNodes,hMem]
    exact hInverseDisp
  have hProductB : diagonal (realNodes (auxiliary d.n 12))*readRect ready.memory d.b d.n d.n-
      readRect ready.memory d.b d.n d.n*diagonal (fun j : Fin d.n => NLANodewiseQuotient.complexWord ready.memory (d.nodeC+2*j.val))=
      readRect ready.memory d.ub d.n d.w*readRect ready.memory d.vb d.w d.n := by
    change diagonal (realNodes (auxiliary n 12))*readRect ready.memory (NLASourceGramLayout.adjointY n w y u v anchor) n n-
      readRect ready.memory (NLASourceGramLayout.adjointY n w y u v anchor) n n*
      diagonal (NLAStructuredNodeExtensionValues.nodeList ready.memory (NLASourceGramLayout.leftNodes n w y u v anchor) n)=_
    rw [hRightNodes,hMem]
    exact hAdjointDisp
  have hAligned : ∀ i j : Fin d.n,
      NLANodewiseQuotient.complexWord ready.memory (d.nodeA+2*i.val)=
      NLANodewiseQuotient.complexWord ready.memory (d.nodeC+2*j.val) → i=j := by
    change ∀ i j : Fin n, NLAStructuredNodeExtensionValues.nodeList ready.memory
      (NLASourceGramLayout.rightNodes n w y u v anchor) n i=
      NLAStructuredNodeExtensionValues.nodeList ready.memory
      (NLASourceGramLayout.leftNodes n w y u v anchor) n j → i=j
    rw [hLeftNodes,hRightNodes]
    intro i j he
    exact False.elim (auxiliary_lists_apart n j i he.symm)
  have hSeparated : NLAStoredStructuredProductCompletionCall.OutputSeparated d := by
    have hYEnd := (NLASourceGramLayout.raw_ends n w y u v anchor).1
    constructor <;> left
    all_goals dsimp [d,productData,NLAStoredStructuredProductProgram.squareWords,
      NLASourceGramLayout.rightNodes,NLASourceGramLayout.leftNodes]
    all_goals omega
  have hArgs := product_inputs n w y u v anchor {prepared with pc:=0} (reset_cache _ _ _ _ _ _ prepared hCache)
  obtain ⟨tProduct,final,heProduct,hhProduct,_,htProduct,hProduct,_,hmProduct,hiProduct,hrProduct⟩ :=
    NLAStoredStructuredProductClient.structuredProductProgram_mul scheme hq d {ready with pc:=0} rfl
      ⟨hArgs.n_eq,hArgs.w_eq,hArgs.a_eq,hArgs.b_eq,hArgs.ua_eq,hArgs.va_eq,hArgs.ub_eq,hArgs.vb_eq,
        hArgs.nodeA_eq,hArgs.nodeC_eq,hArgs.output_eq⟩ hSeparated
      (diagonal (realNodes (auxiliary n 12))) hProductA hProductB hAligned
  have hValue : readRect final.memory y n n=
      readRect prepared.memory anchor n n*(readRect s.memory y n n)ᴴ := by
    change readRect final.memory y n n=readRect ready.memory anchor n n*
      readRect ready.memory (NLASourceGramLayout.adjointY n w y u v anchor) n n at hProduct
    rw [hMem,hYH] at hProduct
    exact hProduct
  have hInverse := NLASourceInverseRecoveryAlgebra.recovery_inverse
    (readRect s.memory y n n) (readRect prepared.memory anchor n n) hK
  have hFresh : NLASourceGramLayout.base n w y u v anchor ≤ NLAStoredStructuredProductProgram.freshBase d := by
    have hNode : NLASourceGramLayout.base n w y u v anchor ≤ NLASourceGramLayout.leftNodes n w y u v anchor := by rfl
    dsimp [NLAStoredStructuredProductProgram.freshBase,d,productData]
    omega
  have hFinalCache : Caches n w y u v anchor final :=
    cache_transfer_high _ _ _ _ _ _
      (cache_transfer_high _ _ _ _ _ _ (reset_cache _ _ _ _ _ _ prepared hCache)
        (NLASourceRecoveryProductCalls.arguments_frame 8000 productArguments product_low {prepared with pc:=0}))
      (by intro i hi;exact hiProduct i (by omega))
  have hPair := NLASourceGramCallTools.pair_trace productArguments _ prepared final tProduct heProduct hhProduct
  have hAll := NLAMatrixLinearForms.chainExecution_append hePrepare hPair
  refine ⟨tPrepare+(productArguments.length+tProduct+2),final,hAll,?_,?_,?_,hFinalCache,?_,?_,?_⟩
  · change tProduct ≤ NLAStoredStructuredProductProgram.productClock q R (productData n w y u v anchor) at htProduct
    dsimp [clock,NLASourceYInversePreparation.preparationClock] at *
    simp only [productArguments,List.length_cons,List.length_nil] at *
    omega
  · rw [hValue];exact hInverse.1
  · rw [hValue];exact hInverse.2
  · intro x hx hAnchor hY
    exact (hmProduct x hY (Or.inl (by omega))).trans
      ((congrFun hMem x).trans (hmPrepare x hx hAnchor))
  · intro i hi
    exact (hiProduct i (by omega)).trans
      ((NLASourceRecoveryProductCalls.arguments_frame 8000 productArguments product_low {prepared with pc:=0} i (by omega)).trans (hiPrepare i hi))
  · intro i hi
    exact (hrProduct i hi).trans ((congrFun (run_reals productArguments {prepared with pc:=0}) i).trans (hrPrepare i hi))

end NLASourceYInverseTrace

