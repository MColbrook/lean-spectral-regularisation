module

public import SpectralRegularisation.Implementation.SourceGramCallToolsWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramKernelCalls
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceGramLayout NLASourceGramAllocation NLASourceGramProgram NLASourceGramSetup
  NLASourceGramCallTools NLARectangularCropRoot NLASourceAuxiliaryNodeValues
open scoped ComplexConjugate

theorem table_call (n w y u v anchor : ℕ) (s : MachineState) (h : Caches n w y u v anchor s) :
    ∃ ticks final, ChainExecution [program tableArguments,NLASourceAuxiliaryTablesProgram.tablesProgram] s ticks final ∧
      ticks ≤ 18*n+27 ∧
      NLAStructuredNodeExtensionValues.nodeList final.memory (leftNodes n w y u v anchor) n=
        NLASourceStructuredGramAlgebra.realNodes (auxiliary n 8) ∧
      NLAStructuredNodeExtensionValues.nodeList final.memory (rightNodes n w y u v anchor) n=
        NLASourceStructuredGramAlgebra.realNodes (auxiliary n 12) ∧
      Caches n w y u v anchor final ∧
      (∀ x<base n w y u v anchor, final.memory x=s.memory x) ∧
      (∀ i, 8050 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  have hArgs := table_inputs n w y u v anchor {s with pc:=0} (reset_cache _ _ _ _ _ _ s h)
  obtain ⟨t,final,he,hh,_,ht,hLeft,hRight,hm,hi,hr⟩ :=
    NLASourceAuxiliaryTablesRoot.tablesProgram_correct n (leftNodes n w y u v anchor)
      (rightNodes n w y u v anchor) {run tableArguments {s with pc:=0} with pc:=0} rfl
      ⟨hArgs.order,hArgs.left_eq,hArgs.right_eq⟩ (Or.inl (by rfl))
  have hMember : tableArguments∈argumentLists := by simp [argumentLists]
  refine ⟨tableArguments.length+t+2,final,pair_trace _ _ _ _ _ he hh,by dsimp [tableArguments];omega,
    nodes_of_words n _ 8 final.memory hLeft,nodes_of_words n _ 12 final.memory hRight,
    pair_cache _ hMember _ _ _ _ _ _ s final h (by intro i hi';exact hi i (by omega)),
    pair_prefix tableArguments s final _ (by
      intro x hx
      apply hm x (Or.inl hx) (Or.inl ?_)
      dsimp [rightNodes,leftNodes]
      omega),
    pair_index_frame _ hMember s final (by intro i hi';exact hi i (by omega)),
    pair_real_frame tableArguments s final (by intro i hi';exact hr i (by omega))⟩

theorem thin_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w y u v anchor : ℕ) (s : MachineState) (h : Caches n w y u v anchor s) :
    ∃ ticks final, ChainExecution [program thinArguments,NLASourceGramThinProgram.thinProgram scheme] s ticks final ∧
      ticks ≤ NLASourceGramThinProgram.clock q R n w+8 ∧
      readRect final.memory (adjointU n w y u v anchor) w n=(readRect s.memory u n w)ᴴ ∧
      readRect final.memory (thinProduct n w y u v anchor) w n=
        (readRect s.memory u n w)ᴴ*readRect s.memory y n n ∧
      Caches n w y u v anchor final ∧
      (∀ x<adjointU n w y u v anchor, final.memory x=s.memory x) ∧
      (∀ i, 8050 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  have hArgs := thin_inputs n w y u v anchor {s with pc:=0} (reset_cache _ _ _ _ _ _ s h)
  have hBase : base n w y u v anchor ≤ adjointU n w y u v anchor := by
    dsimp [adjointU,adjointY,rightNodes,leftNodes];omega
  have hY := (raw_ends n w y u v anchor).1.trans hBase
  have hU := (raw_ends n w y u v anchor).2.1.trans hBase
  have hLater : adjointU n w y u v anchor+2*w*n ≤ thinProduct n w y u v anchor := by
    dsimp [thinProduct]
    nlinarith only [Nat.zero_le (adjointU n w y u v anchor)]
  obtain ⟨t,final,he,hh,_,ht,hAdj,hProduct,_,_,_,hm,hi,hr⟩ :=
    NLASourceGramThinRoot.thinProgram_correct scheme hq n w y u (adjointU n w y u v anchor)
      (thinProduct n w y u v anchor) {run thinArguments {s with pc:=0} with pc:=0} rfl
      ⟨hArgs.order,hArgs.width,hArgs.y_eq,hArgs.u_eq,hArgs.adjoint_eq,hArgs.product_eq⟩ hY hU hLater
  have hMember : thinArguments∈argumentLists := by simp [argumentLists]
  refine ⟨thinArguments.length+t+2,final,pair_trace _ _ _ _ _ he hh,by dsimp [thinArguments];omega,
    ?_,?_,pair_cache _ hMember _ _ _ _ _ _ s final h (by intro i hi';exact hi i (by omega)),
    pair_prefix thinArguments s final _ hm,
    pair_index_frame _ hMember s final (by intro i hi';exact hi i (by omega)),
    pair_real_frame thinArguments s final (by intro i hi';exact hr i (by omega))⟩
  · simpa only [run_memory] using hAdj
  · simpa only [run_memory] using hProduct

theorem negative_call (n w y u v anchor : ℕ) (s : MachineState) (h : Caches n w y u v anchor s) :
    ∃ ticks final, ChainExecution [program negativeArguments,NLASourceWordNegation.negateProgram] s ticks final ∧
      ticks ≤ 7*(2*n*w)+12 ∧
      readRect final.memory (negativeV n w y u v anchor) w n = -readRect s.memory v w n ∧
      Caches n w y u v anchor final ∧
      (∀ x<negativeV n w y u v anchor, final.memory x=s.memory x) ∧
      (∀ i, 8050 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨hCount,hSource,hOutput⟩ := negative_inputs n w y u v anchor {s with pc:=0} (reset_cache _ _ _ _ _ _ s h)
  have hBase : base n w y u v anchor ≤ negativeV n w y u v anchor := by
    dsimp [negativeV,thinProduct,adjointU,adjointY,rightNodes,leftNodes];omega
  have hSep : v+2*w*n ≤ negativeV n w y u v anchor := by
    calc v+2*w*n=v+2*n*w := by ring
         _ ≤ base n w y u v anchor := (raw_ends n w y u v anchor).2.2.1
         _ ≤ _ := hBase
  obtain ⟨t,final,he,hh,_,ht,hValue,hm,_,hi,hr⟩ :=
    NLASourceWordNegation.negateProgram_correct (2*w*n) v (negativeV n w y u v anchor)
      {run negativeArguments {s with pc:=0} with pc:=0} rfl hCount hSource hOutput (Or.inr hSep)
  have hMember : negativeArguments∈argumentLists := by simp [argumentLists]
  have hMatrix := NLASourceWordNegation.negate_words_matrix _ _ v (negativeV n w y u v anchor) w n hValue
  refine ⟨negativeArguments.length+t+2,final,pair_trace _ _ _ _ _ he hh,?_,?_,
    pair_cache _ hMember _ _ _ _ _ _ s final h (by intro i hi';exact hi i (by omega)),
    pair_prefix negativeArguments s final _ (by intro x hx;exact hm x (Or.inl hx)),
    pair_index_frame _ hMember s final (by intro i hi';exact hi i (by omega)),
    pair_real_frame negativeArguments s final (by intro i hi';exact hr i (by omega))⟩
  · dsimp [negativeArguments]
    nlinarith only [ht]
  · simpa only [run_memory] using hMatrix

end NLASourceGramKernelCalls
