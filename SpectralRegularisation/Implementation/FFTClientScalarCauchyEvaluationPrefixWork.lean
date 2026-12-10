module

/- Attributed higher-client port of ScalarCauchyEvaluationPrefixWork; original guarded
source SHA256 24477ef74c15b5250e3ff5f2860cd58bf2e43f11acfe6249eb380af303269bac. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyEvaluationCacheWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyEvaluationPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAFFTClientScalarCauchyEvaluationProgram NLAFFTClientScalarCauchyEvaluationData NLAFFTClientScalarCauchyEvaluationMetadata

structure Output (k m pointsBase leftBase rightBase B ticks : ℕ) (points a b : ℕ→ℂ)
    (initial final : MachineState) : Prop where
  execution : execute (rootProgram k) ticks initial=some final
  pc : final.pc=address k 4
  geometry : Geometry k m pointsBase leftBase rightBase B final
  numerator_words : ∀ i<capacity m,readComplex final.memory (numeratorSource k m B) i=
    (NLAScalarCauchyNumeratorAlgebra.numerator m points a b).coeff i
  denominator_words : ∀ i<capacity m,readComplex final.memory (denominatorSource k m B) i=
    (NLAPolynomialInterpolationAlgebra.pointProduct m points).coeff i
  node_words : ∀ j<samples m,readComplex final.memory (nodeBase k m B) j=
    NLAScalarCauchyExternalNodes.point (samples m) j
  memory : ∀ x : ℕ,x<B ∨ firstArena k m B≤x → final.memory x=initial.memory x
  indices : ∀ i : ℕ,42400 ≤ i → final.indices i=initial.indices i
  registers : ∀ i : ℕ,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤26*m+NLAFFTClientPolynomialWeightedTreeExecution.treeClock k m+25+9*samples m+29

theorem prefix_correct (k m pointsBase leftBase rightBase B : ℕ) (hk : 32 ≤ k)
    (points a b : ℕ→ℂ) (s : MachineState) (hp : s.pc=0)
    (hInput : NLAFFTClientScalarCauchyNumeratorSetup.Inputs m pointsBase leftBase rightBase B s)
    (hPointsBefore : pointsBase+2*m≤B) (hLeftBefore : leftBase+2*m≤B)
    (hRightBefore : rightBase+2*m≤B)
    (hPoints : ∀ i<m,readComplex s.memory pointsBase i=points i)
    (hLeft : ∀ i<m,readComplex s.memory leftBase i=a i)
    (hRight : ∀ i<m,readComplex s.memory rightBase i=b i) :
    ∃ ticks v,Output k m pointsBase leftBase rightBase B ticks points a b s v := by
  let u:=prepared k 0 1 cacheAssignments s
  have heU : execute (rootProgram k) 7 s=some u :=
    setup_execution k 0 1 cacheAssignments (by decide) rfl s hp
  have hI0 : NLAFFTClientScalarCauchyNumeratorSetup.Inputs m pointsBase leftBase rightBase B {s with pc:=0} :=
    ⟨hInput.count,hInput.nodes,hInput.left,hInput.right,hInput.arena⟩
  have hCache : Cached m pointsBase leftBase rightBase B u :=
    cached_transfer m pointsBase leftBase rightBase B (run cacheAssignments {s with pc:=0}) u
      (cache_values m pointsBase leftBase rightBase B {s with pc:=0} hI0) (fun _ _=>rfl)
  have huIndices (i : ℕ) (hlo : 42100 ≤ i) (hhi : i ≤ 42104) : u.indices i=s.indices i := by
    apply prepared_index
    simp [cacheAssignments,destination]
    omega
  have hIU : NLAFFTClientScalarCauchyNumeratorSetup.Inputs m pointsBase leftBase rightBase B {u with pc:=0} :=
    ⟨(huIndices _ (by decide) (by decide)).trans hInput.count,
     (huIndices _ (by decide) (by decide)).trans hInput.nodes,
     (huIndices _ (by decide) (by decide)).trans hInput.left,
     (huIndices _ (by decide) (by decide)).trans hInput.right,
     (huIndices _ (by decide) (by decide)).trans hInput.arena⟩
  have hmU : u.memory=s.memory:=prepared_memory k 0 1 cacheAssignments s
  obtain ⟨tn,rawN,heN,hhN,hpcN,htN,hCN,hDN,hEN,hNN,hNW,hDW,hmN,hiN,hrN⟩:=
    NLAFFTClientScalarCauchyNumeratorExecution.rootProgram_allocated k m pointsBase leftBase rightBase B hk
      points a b {u with pc:=0} rfl hIU hPointsBefore hLeftBefore hRightBefore
      (by simpa only [hmU] using hPoints) (by simpa only [hmU] using hLeft) (by simpa only [hmU] using hRight)
  let vN:=callResult k 1 2 rawN
  have heV : execute (rootProgram k) (tn+1) u=some vN :=
    execute_call k 1 2 (NLAFFTClientScalarCauchyNumeratorProgram.rootProgram k) (by decide) rfl u rawN rfl tn heN hhN
  have hCacheN : Cached m pointsBase leftBase rightBase B vN :=
    cached_transfer m pointsBase leftBase rightBase B u vN hCache (fun i hi=>hiN i (by omega))
  have hWordsN : ∀ i<capacity m,readComplex vN.memory (numeratorSource k m B) i=
      (NLAScalarCauchyNumeratorAlgebra.numerator m points a b).coeff i := by
    simpa only [capacity,hCN,hNN,numeratorSource,vN,callResult,NLAToomDFSController.jumpState,relocateState] using hNW
  have hWordsD : ∀ i<capacity m,readComplex vN.memory (denominatorSource k m B) i=
      (NLAPolynomialInterpolationAlgebra.pointProduct m points).coeff i := by
    simpa only [capacity,denominatorSource,vN,callResult,NLAToomDFSController.jumpState,relocateState] using hDW
  let w:=prepared k 2 3 (nodeAssignments k) vN
  have heW : execute (rootProgram k) 13 vN=some w :=
    setup_execution k 2 3 (nodeAssignments k) (by decide) rfl vN rfl
  obtain ⟨hGeomRaw,hNodeCount,hNodeBase⟩:=node_values k m pointsBase leftBase rightBase B vN hCacheN hCN hDN hNN hEN
  have hGeomW : Geometry k m pointsBase leftBase rightBase B w :=
    geometry_transfer k m pointsBase leftBase rightBase B (run (nodeAssignments k) vN) w hGeomRaw (fun _ _=>rfl)
  have hmW : w.memory=vN.memory:=prepared_memory k 2 3 (nodeAssignments k) vN
  obtain ⟨tw,rawW,heNode,hhNode,hpcNode,htNode,hNodes,hAway,hmNode,hiNode,hrNode⟩:=
    NLAScalarCauchyExternalNodes.nodeProgram_words_correct (samples m) (nodeBase k m B)
      {w with pc:=0} rfl hNodeCount hNodeBase
  let f:=callResult k 3 4 rawW
  have heF : execute (rootProgram k) (tw+1) w=some f :=
    execute_call k 3 4 NLAScalarCauchyExternalNodeTable.nodeProgram (by decide) rfl w rawW rfl tw heNode hhNode
  have hGeomF : Geometry k m pointsBase leftBase rightBase B f := by
    apply geometry_transfer k m pointsBase leftBase rightBase B w f hGeomW
    intro i hi
    have hlo : 42300 ≤ i:=by simp [geometryAddresses] at hi;omega
    exact hiNode i (by omega) (by omega) (by omega)
  have hLowNode : ∀ x<nodeBase k m B,f.memory x=vN.memory x := by
    intro x hx
    exact (hmNode x (Or.inl hx)).trans (congrFun hmW x)
  have hBEnd : B≤nodeBase k m B := by
    have h:=NLAFFTClientScalarCauchyNumeratorSetup.endAddress_ge k m B
    unfold NLAFFTClientScalarCauchyNumeratorSetup.treeBase at h
    exact (by omega : B≤NLAFFTClientScalarCauchyNumeratorSetup.endAddress k m B)
  refine ⟨7+(tn+1)+13+(tw+1),f,?_,rfl,hGeomF,?_,?_,?_,?_,?_,?_,by omega⟩
  · rw [execute_add,execute_add,execute_add,heU,Option.bind_some,heV,Option.bind_some,heW,Option.bind_some]
    exact heF
  · intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame vN.memory f.memory
      (numeratorSource k m B) (capacity m) (nodeBase k m B) hLowNode
      (root_table_ends k m B).2 i hi).trans (hWordsN i hi)
  · intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame vN.memory f.memory
      (denominatorSource k m B) (capacity m) (nodeBase k m B) hLowNode
      (root_table_ends k m B).1 i hi).trans (hWordsD i hi)
  · simpa only [f,callResult,NLAToomDFSController.jumpState,relocateState] using hNodes
  · intro x hx
    have hn : x<nodeBase k m B ∨ nodeBase k m B+2*samples m≤x := by
      rcases hx with hx|hx
      · exact Or.inl (lt_of_lt_of_le hx hBEnd)
      · exact Or.inr hx
    have hpN : x<B ∨ nodeBase k m B≤x := by
      rcases hx with hx|hx
      · exact Or.inl hx
      · right;unfold firstArena at hx;omega
    exact (hmNode x hn).trans ((congrFun hmW x).trans ((hmN x hpN).trans (congrFun hmU x)))
  · intro i hi
    have hwI:=prepared_high k 2 3 i (nodeAssignments k) vN hi (by simp [nodeAssignments,destination])
    have huI:=prepared_high k 0 1 i cacheAssignments s hi (by simp [cacheAssignments,destination])
    exact (hiNode i (by omega) (by omega) (by omega)).trans (hwI.trans ((hiN i (by omega)).trans huI))
  · intro i hi
    exact (hrNode i (by omega)).trans ((congrFun (prepared_registers k 2 3 (nodeAssignments k) vN) i).trans
      ((hrN i hi).trans (congrFun (prepared_registers k 0 1 cacheAssignments s) i)))

end NLAFFTClientScalarCauchyEvaluationPrefix
