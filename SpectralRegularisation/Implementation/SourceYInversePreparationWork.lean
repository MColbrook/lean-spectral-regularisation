module

public import SpectralRegularisation.Implementation.SourceYInverseProgramWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceYInversePreparation
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceRecoveryLayout NLASourceRecoveryCache NLAStructuredInverseRawInput
  NLARectangularCropRoot NLASourceStructuredGramAlgebra NLASourceAuxiliaryNodeValues
  NLASourceInverseRecoveryAlgebra
open scoped ComplexConjugate

def preparationSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  NLASourceGramInverseProgram.sources scheme++
  [program NLASourceRecoveryLayout.allocationArguments]++
  NLASourceRecoveryFactorCall.factorSources scheme++
  NLASourceSavedAdjointPaddingProgram.paddingSources

def preparationClock (q R n w y u v anchor : ℕ) : ℕ :=
  NLASourceGramInverseProgram.clock q R n w y u v anchor+20+
  NLASourceRecoveryFactorCall.factorClock q R n w+
  NLASourceSavedAdjointPaddingProgram.paddingClock n w

theorem private_ends (n w y u v anchor : ℕ) :
    NLASourceGramLayout.base n w y u v anchor ≤ rawStop n w y u v anchor ∧
    NLASourceGramLayout.adjointY n w y u v anchor+2*n*n ≤ rawStop n w y u v anchor ∧
    NLASourceGramLayout.adjointU n w y u v anchor+2*w*n ≤ rawStop n w y u v anchor ∧
    NLASourceGramLayout.negativeAdjointV n w y u v anchor+2*n*w ≤ rawStop n w y u v anchor ∧
    NLASourceGramLayout.leftNodes n w y u v anchor+2*n ≤ rawStop n w y u v anchor := by
  have hG := (Nat.le_add_right (NLASourceGramLayout.gram n w y u v anchor) (2*n*n)).trans
    (raw_ends n w y u v anchor).1
  have hBefore : NLASourceGramLayout.base n w y u v anchor ≤ NLASourceGramLayout.gram n w y u v anchor ∧
      NLASourceGramLayout.adjointY n w y u v anchor+2*n*n ≤ NLASourceGramLayout.gram n w y u v anchor ∧
      NLASourceGramLayout.adjointU n w y u v anchor+2*w*n ≤ NLASourceGramLayout.gram n w y u v anchor ∧
      NLASourceGramLayout.negativeAdjointV n w y u v anchor+2*n*w ≤ NLASourceGramLayout.gram n w y u v anchor ∧
      NLASourceGramLayout.leftNodes n w y u v anchor+2*n ≤ NLASourceGramLayout.gram n w y u v anchor := by
    dsimp [NLASourceGramLayout.gram,NLASourceGramLayout.negativeAdjointV,
      NLASourceGramLayout.generatorRight,NLASourceGramLayout.generatorLeft,
      NLASourceGramLayout.stacked,NLASourceGramLayout.negativeV,NLASourceGramLayout.thinProduct,
      NLASourceGramLayout.adjointU,NLASourceGramLayout.adjointY,NLASourceGramLayout.rightNodes,
      NLASourceGramLayout.leftNodes]
    refine ⟨by omega,by omega,by nlinarith,by omega,by omega⟩
  exact ⟨hBefore.1.trans hG,hBefore.2.1.trans hG,hBefore.2.2.1.trans hG,
    hBefore.2.2.2.1.trans hG,hBefore.2.2.2.2.trans hG⟩

/-- The actual preprocessing/inversion/factor/padding execution derives both
displacements needed for recovery from the original ordinary Y,U,V words.
The old output anchor may alias original arrays; private adjoints are used. -/
theorem preparation_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w y u v anchor : ℕ) (hw : 1 ≤ w) (s : MachineState)
    (h : NLASourceGramLayout.Inputs n w y u v anchor s)
    (hUnit : IsUnit (readRect s.memory y n n))
    (hDisp : diagonal (realNodes (auxiliary n 8))*readRect s.memory y n n-
      readRect s.memory y n n*diagonal (realNodes (auxiliary n 12))=
        readRect s.memory u n w*readRect s.memory v w n) :
    ∃ ticks final, ChainExecution (preparationSources scheme) s ticks final ∧
      ticks ≤ preparationClock q R n w y u v anchor ∧
      readRect final.memory anchor n n*((readRect s.memory y n n)ᴴ*readRect s.memory y n n)=1 ∧
      readRect final.memory (NLASourceGramLayout.adjointY n w y u v anchor) n n=(readRect s.memory y n n)ᴴ ∧
      NLAStructuredNodeExtensionValues.nodeList final.memory (NLASourceGramLayout.leftNodes n w y u v anchor) n=realNodes (auxiliary n 8) ∧
      NLAStructuredNodeExtensionValues.nodeList final.memory (NLASourceGramLayout.rightNodes n w y u v anchor) n=realNodes (auxiliary n 12) ∧
      diagonal (realNodes (auxiliary n 12))*readRect final.memory anchor n n-
        readRect final.memory anchor n n*diagonal (realNodes (auxiliary n 12))=
        readRect final.memory (negativeLeft n w y u v anchor) n (w+w)*
        readRect final.memory (rightProduct n w y u v anchor) (w+w) n ∧
      diagonal (realNodes (auxiliary n 12))*readRect final.memory (NLASourceGramLayout.adjointY n w y u v anchor) n n-
        readRect final.memory (NLASourceGramLayout.adjointY n w y u v anchor) n n*diagonal (realNodes (auxiliary n 8))=
        readRect final.memory (paddedLeft n w y u v anchor) n (w+w)*
        readRect final.memory (paddedRight n w y u v anchor) (w+w) n ∧
      Caches n w y u v anchor final ∧
      (∀ x, x<NLASourceGramLayout.base n w y u v anchor →
        (x<anchor ∨ anchor+2*n*n ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 9300 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨tInv,inv,heInv,htInv,hK,hRight,hYH,hG,hA,hB,hU,hV,hRaw,hCache,hmInv,hiInv,hrInv⟩ :=
    NLASourceGramInverseData.inverse_gram_data_trace scheme hq n w y u v anchor hw s h hUnit hDisp
  let allocated := run NLASourceRecoveryLayout.allocationArguments {inv with pc:=0}
  obtain ⟨heAlloc,hhAlloc,hAllocated,hmAlloc,hrAlloc,hiAlloc⟩ :=
    NLASourceRecoveryAllocation.allocation_execute n w y u v anchor {inv with pc:=0} rfl
      (NLASourceGramCallTools.reset_cache _ _ _ _ _ _ inv hCache)
  have heAllocation : ChainExecution [program NLASourceRecoveryLayout.allocationArguments] inv 20 allocated := by
    have he := ChainExecution.cons (program NLASourceRecoveryLayout.allocationArguments) [] inv allocated allocated
      19 0 heAlloc hhAlloc (ChainExecution.nil allocated)
    convert he using 1
  obtain ⟨tFactors,factors,heFactors,htFactors,hLeft,hRProduct,hNegative,hFactorCache,hmFactors,hiFactors,hrFactors⟩ :=
    NLASourceRecoveryFactorCall.factor_call scheme hq n w y u v anchor allocated hAllocated
  obtain ⟨tPad,final,hePad,htPad,hPadLeft,hPadRight,hFinalCache,hmPad,hiPad,hrPad⟩ :=
    NLASourceSavedAdjointPaddingTrace.padding_trace n w y u v anchor factors hFactorCache
  have hEnds := raw_ends n w y u v anchor
  have hPrivate := private_ends n w y u v anchor
  have hStop : rawStop n w y u v anchor ≤ savedAdjointU n w y u v anchor := by
    dsimp [savedAdjointU,negativeLeft,rightProduct,leftProduct]
    omega
  have hKeep (x : ℕ) (hx : x<rawStop n w y u v anchor) : final.memory x=inv.memory x :=
    (hmPad x (by omega)).trans ((hmFactors x hx).trans (congrFun hmAlloc x))
  have hFactorKeep (x : ℕ) (hx : x<rawStop n w y u v anchor) : factors.memory x=inv.memory x :=
    (hmFactors x hx).trans (congrFun hmAlloc x)
  have hKeepK := readRect_prefix inv.memory final.memory anchor n n _ hEnds.2.2.2.2 hKeep
  have hKeepYH := readRect_prefix inv.memory final.memory _ n n _ hPrivate.2.1 hKeep
  have hKeepA := nodeList_prefix inv.memory final.memory _ n _ hPrivate.2.2.2.2 hKeep
  have hKeepB := nodeList_prefix inv.memory final.memory _ n _ hEnds.2.2.2.1 hKeep
  have hFactorU := readRect_prefix inv.memory factors.memory _ w n _ hPrivate.2.2.1 hFactorKeep
  have hFactorV := readRect_prefix inv.memory factors.memory _ n w _ hPrivate.2.2.2.1 hFactorKeep
  have hNegativeEnd : negativeLeft n w y u v anchor+2*n*(w+w) ≤ savedAdjointU n w y u v anchor := by rfl
  have hRProductEnd : rightProduct n w y u v anchor+2*(w+w)*n ≤ savedAdjointU n w y u v anchor := by
    dsimp [savedAdjointU,negativeLeft,wideWords]
    nlinarith
  have hFinalNegative := readRect_prefix factors.memory final.memory _ n (w+w) _ hNegativeEnd hmPad
  have hFinalRight := readRect_prefix factors.memory final.memory _ (w+w) n _ hRProductEnd hmPad
  have hInvDisplacement := inverse_displacement
    (diagonal (realNodes (auxiliary n 12)))
    (readRect inv.memory (NLASourceGramLayout.gram n w y u v anchor) n n)
    (readRect inv.memory anchor n n)
    (readRect inv.memory (NLASourceGramLayout.generatorLeft n w y u v anchor) n (w+w))
    (readRect inv.memory (NLASourceGramLayout.generatorRight n w y u v anchor) (w+w) n)
    (by rw [hG];exact hK) (by rw [hG];exact hRight) (by rw [←hB];exact hRaw.displacement)
  have hInverseFinal : diagonal (realNodes (auxiliary n 12))*readRect final.memory anchor n n-
      readRect final.memory anchor n n*diagonal (realNodes (auxiliary n 12))=
      readRect final.memory (negativeLeft n w y u v anchor) n (w+w)*
      readRect final.memory (rightProduct n w y u v anchor) (w+w) n := by
    rw [hKeepK,hFinalNegative,hFinalRight,hNegative,hRProduct]
    simpa only [allocated,run_memory,Matrix.neg_mul] using hInvDisplacement
  have hAdjointFinal : diagonal (realNodes (auxiliary n 12))*
      readRect final.memory (NLASourceGramLayout.adjointY n w y u v anchor) n n-
      readRect final.memory (NLASourceGramLayout.adjointY n w y u v anchor) n n*
      diagonal (realNodes (auxiliary n 8))=
      readRect final.memory (paddedLeft n w y u v anchor) n (w+w)*
      readRect final.memory (paddedRight n w y u v anchor) (w+w) n := by
    rw [hKeepYH,hYH,hPadLeft,hPadRight,hFactorV,hFactorU,hV,hU,padded_product]
    exact adjoint_displacement (auxiliary n 8) (auxiliary n 12) _ _ _ hDisp
  have hAll := NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append
      (NLAMatrixLinearForms.chainExecution_append heInv heAllocation) heFactors) hePad
  refine ⟨tInv+20+tFactors+tPad,final,hAll,by dsimp [preparationClock];omega,?_,
    hKeepYH.trans hYH,hKeepA.trans hA,hKeepB.trans hB,hInverseFinal,hAdjointFinal,hFinalCache,?_,?_,?_⟩
  · rw [hKeepK]
    exact hK
  · intro x hx hOutside
    exact (hKeep x (by omega)).trans (hmInv x hx hOutside)
  · intro i hi
    exact (hiPad i hi).trans ((hiFactors i hi).trans ((hiAlloc i hi).trans (hiInv i (by omega))))
  · intro i hi
    exact (hrPad i hi).trans ((hrFactors i hi).trans ((congrFun hrAlloc i).trans (hrInv i hi)))

end NLASourceYInversePreparation
