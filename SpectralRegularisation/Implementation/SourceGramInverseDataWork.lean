module

public import SpectralRegularisation.Implementation.SourceGramDataRootWork
public import SpectralRegularisation.Implementation.SourceGramInverseProgramWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramInverseData
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceGramLayout NLASourceGramAllocation NLASourceGramSetup NLASourceGramCallTools
  NLASourceGramInverseProgram NLARectangularCropRoot NLAStructuredInverseRawInput
  NLASourceAuxiliaryNodeValues NLASourceStructuredGramAlgebra
open scoped ComplexConjugate

/-- The original low-width Y is the only supplied matrix, besides its
ordinary displacement factors. The whole Gram construction runs before the
uniform inverse backend. Its output is the inverse of the computed Gram;
the preserved actual Yᴴ is available for the subsequent recovery product. -/
theorem inverse_gram_data_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w y u v anchor : ℕ) (hw : 1 ≤ w) (s : MachineState) (h : Inputs n w y u v anchor s)
    (hUnit : IsUnit (readRect s.memory y n n))
    (hDisp : diagonal (realNodes (auxiliary n 8))*readRect s.memory y n n-
      readRect s.memory y n n*diagonal (realNodes (auxiliary n 12))=
        readRect s.memory u n w*readRect s.memory v w n) :
    ∃ ticks final, ChainExecution (sources scheme) s ticks final ∧ ticks ≤ clock q R n w y u v anchor ∧
      readRect final.memory anchor n n*((readRect s.memory y n n)ᴴ*readRect s.memory y n n)=1 ∧
      ((readRect s.memory y n n)ᴴ*readRect s.memory y n n)*readRect final.memory anchor n n=1 ∧
      readRect final.memory (adjointY n w y u v anchor) n n=(readRect s.memory y n n)ᴴ ∧
      readRect final.memory (NLASourceGramLayout.gram n w y u v anchor) n n=
        (readRect s.memory y n n)ᴴ*readRect s.memory y n n ∧
      NLAStructuredNodeExtensionValues.nodeList final.memory (leftNodes n w y u v anchor) n=realNodes (auxiliary n 8) ∧
      NLAStructuredNodeExtensionValues.nodeList final.memory (rightNodes n w y u v anchor) n=realNodes (auxiliary n 12) ∧
      readRect final.memory (adjointU n w y u v anchor) w n=(readRect s.memory u n w)ᴴ ∧
      readRect final.memory (negativeAdjointV n w y u v anchor) n w= -(readRect s.memory v w n)ᴴ ∧
      RawInput n (w+w) (NLASourceGramLayout.gram n w y u v anchor)
        (generatorLeft n w y u v anchor) (generatorRight n w y u v anchor)
        (rightNodes n w y u v anchor) final.memory ∧
      Caches n w y u v anchor final ∧
      (∀ x, x<base n w y u v anchor → (x<anchor ∨ anchor+2*n*n ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 8050 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  have h0 : Inputs n w y u v anchor {s with pc:=0} := ⟨h.order,h.width,h.y_eq,h.u_eq,h.v_eq,h.anchor_eq⟩
  obtain ⟨tGram,stored,heGram,hhGram,_,htGram,hGram,hAdj,hStoredA,hStoredB,hStoredU,hStoredV,hRaw,hCache,hmGram,hiGram,hrGram⟩ :=
    NLASourceGramDataRoot.gramProgram_correct scheme hq n w y u v anchor {s with pc:=0} rfl h0 hUnit hDisp
  let ready := run inverseArguments {stored with pc:=0}
  have hArgs := inverse_arguments_inputs n w y u v anchor {stored with pc:=0} (reset_cache _ _ _ _ _ _ stored hCache)
  have hMem : ready.memory=stored.memory := run_memory inverseArguments {stored with pc:=0}
  have hReadyRaw : RawInput n (w+w) (NLASourceGramLayout.gram n w y u v anchor)
      (generatorLeft n w y u v anchor) (generatorRight n w y u v anchor)
      (rightNodes n w y u v anchor) ready.memory := by rw [hMem];exact hRaw
  obtain ⟨tInverse,final,heInverse,hhInverse,_,htInverse,hLeft,hRight,hmInverse,hiInverse,hrInverse⟩ :=
    NLAStructuredInverseArbitraryRoot.rootProgram_correct scheme hq n (w+w)
      (NLASourceGramLayout.gram n w y u v anchor) (generatorLeft n w y u v anchor)
      (generatorRight n w y u v anchor) (rightNodes n w y u v anchor) anchor (by omega)
      {ready with pc:=0} rfl
      ⟨hArgs.order,hArgs.width,hArgs.matrix_eq,hArgs.left_eq,hArgs.right_eq,hArgs.nodes_eq,hArgs.output_eq⟩ hReadyRaw
  obtain ⟨heArgs,hhArgs,_⟩ := program_correct inverseArguments {stored with pc:=0} rfl
  have hEndGram : NLASourceGramLayout.gram n w y u v anchor ≤
      NLAStructuredInverseArbitraryProgram.rawEnd n (w+w) (NLASourceGramLayout.gram n w y u v anchor)
        (generatorLeft n w y u v anchor) (generatorRight n w y u v anchor) (rightNodes n w y u v anchor) anchor := by
    dsimp [NLAStructuredInverseArbitraryProgram.rawEnd]
    omega
  have hLayout : anchor+2*n*n ≤ base n w y u v anchor ∧
      base n w y u v anchor ≤ adjointY n w y u v anchor ∧
      adjointY n w y u v anchor+2*n*n ≤ NLASourceGramLayout.gram n w y u v anchor := by
    constructor
    · exact (raw_ends n w y u v anchor).2.2.2
    dsimp [NLASourceGramLayout.gram,negativeAdjointV,generatorRight,generatorLeft,stacked,negativeV,thinProduct,adjointU,adjointY,rightNodes,leftNodes]
    constructor <;> omega
  obtain ⟨stop,hStop,hmRoot⟩ := hmInverse
  have hAdjFinal : readRect final.memory (adjointY n w y u v anchor) n n=(readRect s.memory y n n)ᴴ := by
    rw [←hAdj]
    apply readRect_words
    intro j hj
    exact (hmRoot _ (Or.inr (by omega)) (Or.inl (by omega))).trans
      (congrFun hMem (adjointY n w y u v anchor+j))
  have hCacheReady : Caches n w y u v anchor ready :=
    cache_transfer _ _ _ _ _ _ (reset_cache _ _ _ _ _ _ stored hCache)
      (by intro i hi;exact inverse_arguments_frame {stored with pc:=0} i (by omega))
  have hCacheFinal : Caches n w y u v anchor final :=
    cache_transfer _ _ _ _ _ _ hCacheReady (by intro i hi;exact hiInverse i (by omega))
  have hLower : base n w y u v anchor ≤ NLASourceGramLayout.gram n w y u v anchor ∧
      base n w y u v anchor ≤ generatorLeft n w y u v anchor ∧
      base n w y u v anchor ≤ generatorRight n w y u v anchor ∧
      base n w y u v anchor ≤ rightNodes n w y u v anchor := by
    dsimp [NLASourceGramLayout.gram,negativeAdjointV,generatorRight,generatorLeft,stacked,negativeV,thinProduct,adjointU,adjointY,rightNodes,leftNodes]
    omega
  let rawStop := NLAStructuredInverseArbitraryProgram.rawEnd n (w+w)
    (NLASourceGramLayout.gram n w y u v anchor) (generatorLeft n w y u v anchor)
    (generatorRight n w y u v anchor) (rightNodes n w y u v anchor) anchor
  have hEnds : NLASourceGramLayout.gram n w y u v anchor+2*n*n ≤ rawStop ∧
      generatorLeft n w y u v anchor+2*n*(w+w) ≤ rawStop ∧
      generatorRight n w y u v anchor+2*(w+w)*n ≤ rawStop ∧
      rightNodes n w y u v anchor+2*n ≤ rawStop := by
    dsimp [rawStop,NLAStructuredInverseArbitraryProgram.rawEnd]
    omega
  have hMemory (x : ℕ) (hx : base n w y u v anchor ≤ x) (hEnd : x<rawStop) :
      final.memory x=stored.memory x :=
    (hmRoot x (Or.inr (by omega)) (Or.inl hEnd)).trans (congrFun hMem x)
  have hKeepG : readRect final.memory (NLASourceGramLayout.gram n w y u v anchor) n n=
      readRect stored.memory (NLASourceGramLayout.gram n w y u v anchor) n n := by
    apply readRect_words
    intro j hj
    exact hMemory _ (by omega) (by omega)
  have hKeepU : readRect final.memory (generatorLeft n w y u v anchor) n (w+w)=
      readRect stored.memory (generatorLeft n w y u v anchor) n (w+w) := by
    apply readRect_words
    intro j hj
    exact hMemory _ (by omega) (by omega)
  have hKeepV : readRect final.memory (generatorRight n w y u v anchor) (w+w) n=
      readRect stored.memory (generatorRight n w y u v anchor) (w+w) n := by
    apply readRect_words
    intro j hj
    exact hMemory _ (by omega) (by omega)
  have hKeepNodes : NLAStructuredNodeExtensionValues.nodeList final.memory (rightNodes n w y u v anchor) n=
      NLAStructuredNodeExtensionValues.nodeList stored.memory (rightNodes n w y u v anchor) n := by
    funext i
    apply Complex.ext <;> dsimp [NLAStructuredNodeExtensionValues.nodeList]
    all_goals exact hMemory _ (by omega) (by omega)
  have hRawFinal : RawInput n (w+w) (NLASourceGramLayout.gram n w y u v anchor)
      (generatorLeft n w y u v anchor) (generatorRight n w y u v anchor)
      (rightNodes n w y u v anchor) final.memory := by
    constructor
    · rw [hKeepG]
      exact hRaw.positive
    · rw [hKeepNodes,hKeepG,hKeepU,hKeepV]
      exact hRaw.displacement
    · rw [hKeepNodes]
      exact hRaw.injective
    · rw [hKeepNodes]
      exact hRaw.node_bound
  have hSavedLower : base n w y u v anchor ≤ leftNodes n w y u v anchor ∧
      base n w y u v anchor ≤ adjointU n w y u v anchor ∧
      base n w y u v anchor ≤ negativeAdjointV n w y u v anchor := by
    dsimp [leftNodes,negativeAdjointV,generatorRight,generatorLeft,stacked,negativeV,thinProduct,adjointU,adjointY,rightNodes]
    omega
  have hSavedBefore : leftNodes n w y u v anchor+2*n ≤ NLASourceGramLayout.gram n w y u v anchor ∧
      adjointU n w y u v anchor+2*w*n ≤ NLASourceGramLayout.gram n w y u v anchor ∧
      negativeAdjointV n w y u v anchor+2*n*w ≤ NLASourceGramLayout.gram n w y u v anchor := by
    dsimp [NLASourceGramLayout.gram,negativeAdjointV,generatorRight,generatorLeft,stacked,negativeV,thinProduct,adjointU,adjointY,rightNodes]
    constructor
    · omega
    constructor <;> nlinarith
  have hSavedEnds : leftNodes n w y u v anchor+2*n ≤ rawStop ∧
      adjointU n w y u v anchor+2*w*n ≤ rawStop ∧
      negativeAdjointV n w y u v anchor+2*n*w ≤ rawStop :=
    ⟨hSavedBefore.1.trans hEndGram,hSavedBefore.2.1.trans hEndGram,hSavedBefore.2.2.trans hEndGram⟩
  have hKeepA : NLAStructuredNodeExtensionValues.nodeList final.memory (leftNodes n w y u v anchor) n=
      NLAStructuredNodeExtensionValues.nodeList stored.memory (leftNodes n w y u v anchor) n := by
    funext i
    have hi := i.isLt
    apply Complex.ext <;> dsimp [NLAStructuredNodeExtensionValues.nodeList]
    all_goals exact hMemory _ (by omega) (by omega)
  have hKeepAdjU : readRect final.memory (adjointU n w y u v anchor) w n=
      readRect stored.memory (adjointU n w y u v anchor) w n := by
    apply readRect_words
    intro j hj
    exact hMemory _ (by omega) (by omega)
  have hKeepNegAdj : readRect final.memory (negativeAdjointV n w y u v anchor) n w=
      readRect stored.memory (negativeAdjointV n w y u v anchor) n w := by
    apply readRect_words
    intro j hj
    exact hMemory _ (by omega) (by omega)
  have hTail := ChainExecution.cons (NLAStructuredInverseArbitraryProgram.rootProgram scheme) []
    ready final final tInverse 0 heInverse hhInverse (ChainExecution.nil final)
  have hReadyTail := ChainExecution.cons (program inverseArguments) _ stored ready final 7 _ heArgs hhArgs hTail
  have hAll := ChainExecution.cons (NLASourceGramProgram.gramProgram scheme) _ s stored final tGram _ heGram hhGram hReadyTail
  refine ⟨tGram+tInverse+10,final,?_,?_,?_,?_,hAdjFinal,hKeepG.trans hGram,hKeepA.trans hStoredA,hKeepNodes.trans hStoredB,hKeepAdjU.trans hStoredU,hKeepNegAdj.trans hStoredV,hRawFinal,hCacheFinal,?_,?_,?_⟩
  · convert hAll using 1 <;> first | rfl | omega
  · dsimp [clock]
    omega
  · rw [hMem,hGram] at hLeft
    exact hLeft
  · rw [hMem,hGram] at hRight
    exact hRight
  · intro x hx hOutside
    exact (hmRoot x hOutside (Or.inl (by omega))).trans ((congrFun hMem x).trans (hmGram x hx))
  · intro i hi
    exact (hiInverse i (by omega)).trans ((inverse_arguments_frame {stored with pc:=0} i (by omega)).trans (hiGram i hi))
  · intro i hi
    exact (hrInverse i hi).trans ((congrFun (run_reals inverseArguments {stored with pc:=0}) i).trans (hrGram i hi))

end NLASourceGramInverseData
