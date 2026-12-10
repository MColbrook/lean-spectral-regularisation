module

public import SpectralRegularisation.Implementation.SourceGramKernelCallsWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramPrefix
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceGramLayout NLASourceGramAllocation NLASourceGramProgram NLASourceGramSetup
  NLASourceGramCallTools NLASourceGramKernelCalls NLARectangularCropRoot
  NLAStructuredInverseRawInput NLASourceAuxiliaryNodeValues NLASourceStructuredGramAlgebra
open scoped ComplexConjugate

def prefixSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program allocationArguments,
  program tableArguments,NLASourceAuxiliaryTablesProgram.tablesProgram,
  program adjointArguments,NLARectangularConjugateTranspose.transposeProgram,
  program thinArguments,NLASourceGramThinProgram.thinProgram scheme,
  program negativeArguments,NLASourceWordNegation.negateProgram]

def prefixClock (q R n w : ℕ) : ℕ :=
  (18*n+22)+80*(n+n+1)^2+NLASourceGramThinProgram.clock q R n w+(7*(2*n*w)+7)+56

/-- The ordinary six-word input is enough for this whole executed prefix.
No nodes, adjoints, thin products, or initialized output arrays are supplied. -/
theorem prefix_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w y u v anchor : ℕ) (s : MachineState) (h : Inputs n w y u v anchor s) :
    ∃ ticks final, ChainExecution (prefixSources scheme) s ticks final ∧ ticks ≤ prefixClock q R n w ∧
      NLAStructuredNodeExtensionValues.nodeList final.memory (leftNodes n w y u v anchor) n=realNodes (auxiliary n 8) ∧
      NLAStructuredNodeExtensionValues.nodeList final.memory (rightNodes n w y u v anchor) n=realNodes (auxiliary n 12) ∧
      readRect final.memory (adjointY n w y u v anchor) n n=(readRect s.memory y n n)ᴴ ∧
      readRect final.memory (adjointU n w y u v anchor) w n=(readRect s.memory u n w)ᴴ ∧
      readRect final.memory (thinProduct n w y u v anchor) w n=
        (readRect s.memory u n w)ᴴ*readRect s.memory y n n ∧
      readRect final.memory (negativeV n w y u v anchor) w n= -readRect s.memory v w n ∧
      Caches n w y u v anchor final ∧
      (∀ x<base n w y u v anchor, final.memory x=s.memory x) ∧
      (∀ i, 8050 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  have h0 : Inputs n w y u v anchor {s with pc:=0} :=
    ⟨h.order,h.width,h.y_eq,h.u_eq,h.v_eq,h.anchor_eq⟩
  let allocated := run allocationArguments {s with pc:=0}
  obtain ⟨heAlloc,hhAlloc,hCache,_,_,_⟩ := allocation_execute n w y u v anchor {s with pc:=0} rfl h0
  have hAllocate : ChainExecution [program allocationArguments] s 32 allocated := by
    have hAll := ChainExecution.cons (program allocationArguments) [] s allocated allocated 31 0
      heAlloc hhAlloc (ChainExecution.nil allocated)
    simpa using hAll
  obtain ⟨tTable,table,heTable,htTable,hLeft,hRight,hTableCache,hmTable,hiTable,hrTable⟩ :=
    table_call n w y u v anchor allocated hCache
  obtain ⟨tAdj,adj,heAdj,htAdj,hAdj,hAdjCache,hmAdj,hiAdj,hrAdj⟩ :=
    transpose_call adjointArguments (by simp [argumentLists]) n w y u v anchor n n y
      (adjointY n w y u v anchor) table hTableCache
      (adjoint_inputs n w y u v anchor {table with pc:=0} (reset_cache _ _ _ _ _ _ table hTableCache))
  obtain ⟨tThin,thin,heThin,htThin,hU,hT,hThinCache,hmThin,hiThin,hrThin⟩ :=
    thin_call scheme hq n w y u v anchor adj hAdjCache
  obtain ⟨tNeg,final,heNeg,htNeg,hNeg,hFinalCache,hmNeg,hiNeg,hrNeg⟩ :=
    negative_call n w y u v anchor thin hThinCache
  have hOrder : base n w y u v anchor ≤ adjointY n w y u v anchor ∧
      adjointY n w y u v anchor+2*n*n ≤ adjointU n w y u v anchor ∧
      adjointU n w y u v anchor+2*w*n ≤ thinProduct n w y u v anchor ∧
      thinProduct n w y u v anchor+2*w*n ≤ negativeV n w y u v anchor := by
    dsimp [adjointY,adjointU,thinProduct,negativeV,rightNodes,leftNodes]
    constructor
    · omega
    constructor
    · omega
    constructor <;> nlinarith
  have hAdjRaw (x : ℕ) (hx : x<base n w y u v anchor) : adj.memory x=s.memory x := by
    exact (hmAdj x (by omega)).trans ((hmTable x hx).trans (congrFun (run_memory allocationArguments {s with pc:=0}) x))
  have hYAdj : readRect adj.memory y n n=readRect s.memory y n n :=
    readRect_prefix s.memory adj.memory y n n _ (raw_ends n w y u v anchor).1 hAdjRaw
  have hUAdj : readRect adj.memory u n w=readRect s.memory u n w :=
    readRect_prefix s.memory adj.memory u n w _ (raw_ends n w y u v anchor).2.1 hAdjRaw
  have hAdjValue : readRect adj.memory (adjointY n w y u v anchor) n n=(readRect s.memory y n n)ᴴ := by
    rw [hAdj]
    congr 1
    apply readRect_prefix s.memory table.memory y n n _ (raw_ends n w y u v anchor).1
    intro x hx
    exact (hmTable x hx).trans (congrFun (run_memory allocationArguments {s with pc:=0}) x)
  have hThinRaw (x : ℕ) (hx : x<base n w y u v anchor) : thin.memory x=s.memory x :=
    (hmThin x (by omega)).trans (hAdjRaw x hx)
  have hVThin : readRect thin.memory v w n=readRect s.memory v w n := by
    apply readRect_prefix s.memory thin.memory v w n _ _ hThinRaw
    convert (raw_ends n w y u v anchor).2.2.1 using 1 <;> ring
  have hFinalAdj (x : ℕ) (hx : x<adjointU n w y u v anchor) : final.memory x=adj.memory x :=
    (hmNeg x (by omega)).trans (hmThin x hx)
  have hFinalTable (x : ℕ) (hx : x<adjointY n w y u v anchor) : final.memory x=table.memory x :=
    (hFinalAdj x (by omega)).trans (hmAdj x hx)
  have hFinalRaw (x : ℕ) (hx : x<base n w y u v anchor) : final.memory x=s.memory x :=
    (hmNeg x (by omega)).trans (hThinRaw x hx)
  have hAll := NLAMatrixLinearForms.chainExecution_append
    (NLAMatrixLinearForms.chainExecution_append
      (NLAMatrixLinearForms.chainExecution_append
        (NLAMatrixLinearForms.chainExecution_append hAllocate heTable) heAdj) heThin) heNeg
  refine ⟨32+tTable+tAdj+tThin+tNeg,final,?_,?_,?_,?_,?_,?_,?_,?_,hFinalCache,hFinalRaw,?_,?_⟩
  · exact hAll
  · dsimp [prefixClock]
    simp only [adjointArguments,List.length_cons,List.length_nil] at htAdj
    omega
  · rw [nodeList_prefix table.memory final.memory (leftNodes n w y u v anchor) n _ (by
      dsimp [adjointY,rightNodes];omega) hFinalTable,hLeft]
  · rw [nodeList_prefix table.memory final.memory (rightNodes n w y u v anchor) n _ (by rfl) hFinalTable,hRight]
  · rw [readRect_prefix adj.memory final.memory (adjointY n w y u v anchor) n n _ hOrder.2.1 hFinalAdj,hAdjValue]
  · rw [readRect_prefix thin.memory final.memory (adjointU n w y u v anchor) w n _ (by omega) hmNeg,hU,hUAdj]
  · rw [readRect_prefix thin.memory final.memory (thinProduct n w y u v anchor) w n _ hOrder.2.2.2 hmNeg,hT,hUAdj,hYAdj]
  · rw [hNeg,hVThin]
  · intro i hi
    exact (hiNeg i hi).trans ((hiThin i hi).trans ((hiAdj i hi).trans ((hiTable i hi).trans
      (allocation_high_frame {s with pc:=0} i hi))))
  · intro i hi
    exact (hrNeg i hi).trans ((hrThin i hi).trans ((hrAdj i hi).trans ((hrTable i hi).trans
      (congrFun (run_reals allocationArguments {s with pc:=0}) i))))

end NLASourceGramPrefix
