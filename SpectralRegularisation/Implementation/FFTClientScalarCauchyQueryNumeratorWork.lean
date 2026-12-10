module

/- Attributed actual arbitrary-query cofactor consumer port of
ScalarCauchyQueryNumeratorWork; original source SHA256
4271916dcae8676ac15829d8473b48fb4b5e566142c6d65962250e9e4c225b46. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyQueryCacheWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyQueryNumerator
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAFFTClientScalarCauchyQueryProgram NLAFFTClientScalarCauchyQueryData NLAFFTClientScalarCauchyQueryMetadata

structure Output (k m r pointsBase leftBase rightBase queryBase B ticks : ℕ) (points a b z : ℕ→ℂ)
    (initial final : MachineState) : Prop where
  execution : execute (rootProgram k) ticks initial=some final
  pc : final.pc=address k 2
  cache : Cached m r pointsBase leftBase rightBase queryBase B final
  capacityPointer : final.indices 3114=capacity m
  denominatorPointer : final.indices 3115=denominatorSource k m B
  endPointer : final.indices 3120=firstArena k m B
  numeratorPointer : final.indices 3116=numeratorSource k m B
  numerator_words : ∀ i<capacity m,readComplex final.memory (numeratorSource k m B) i=
    (NLAScalarCauchyNumeratorAlgebra.numerator m points a b).coeff i
  denominator_words : ∀ i<capacity m,readComplex final.memory (denominatorSource k m B) i=
    (NLAPolynomialInterpolationAlgebra.pointProduct m points).coeff i
  query_words : ∀ j<r,readComplex final.memory queryBase j=z j
  memory : ∀ x : ℕ,x<B ∨ firstArena k m B≤x → final.memory x=initial.memory x
  indices : ∀ i : ℕ,42400 ≤ i → final.indices i=initial.indices i
  registers : ∀ i : ℕ,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤26*m+NLAFFTClientPolynomialWeightedTreeExecution.treeClock k m+25+10

theorem front_correct (k m r pointsBase leftBase rightBase queryBase B : ℕ) (hk : 32≤k)
    (points a b z : ℕ→ℂ) (s : MachineState) (hp : s.pc=0)
    (hInput : NLAFFTClientScalarCauchyNumeratorSetup.Inputs m pointsBase leftBase rightBase B s)
    (hCount : s.indices 42105=r) (hQuery : s.indices 42106=queryBase)
    (hPointsBefore : pointsBase+2*m≤B) (hLeftBefore : leftBase+2*m≤B)
    (hRightBefore : rightBase+2*m≤B) (hQueryBefore : queryBase+2*r≤B)
    (hPoints : ∀ i<m,readComplex s.memory pointsBase i=points i)
    (hLeft : ∀ i<m,readComplex s.memory leftBase i=a i)
    (hRight : ∀ i<m,readComplex s.memory rightBase i=b i)
    (hQueries : ∀ j<r,readComplex s.memory queryBase j=z j) :
    ∃ ticks v,Output k m r pointsBase leftBase rightBase queryBase B ticks points a b z s v := by
  let u:=prepared k 0 1 cacheAssignments s
  have heU : execute (rootProgram k) 9 s=some u :=
    setup_execution k 0 1 cacheAssignments (by decide) rfl s hp
  have hI0 : NLAFFTClientScalarCauchyNumeratorSetup.Inputs m pointsBase leftBase rightBase B {s with pc:=0} :=
    ⟨hInput.count,hInput.nodes,hInput.left,hInput.right,hInput.arena⟩
  have hCache : Cached m r pointsBase leftBase rightBase queryBase B u :=
    cached_transfer m r pointsBase leftBase rightBase queryBase B (run cacheAssignments {s with pc:=0}) u
      (cache_values m r pointsBase leftBase rightBase queryBase B {s with pc:=0} hI0 hCount hQuery) (fun _ _=>rfl)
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
  have hCacheN : Cached m r pointsBase leftBase rightBase queryBase B vN :=
    cached_transfer m r pointsBase leftBase rightBase queryBase B u vN hCache (fun i hi=>hiN i (by omega))
  have hWordsN : ∀ i<capacity m,readComplex vN.memory (numeratorSource k m B) i=
      (NLAScalarCauchyNumeratorAlgebra.numerator m points a b).coeff i := by
    simpa only [capacity,hCN,hNN,numeratorSource,vN,callResult,NLAToomDFSController.jumpState,relocateState] using hNW
  have hWordsD : ∀ i<capacity m,readComplex vN.memory (denominatorSource k m B) i=
      (NLAPolynomialInterpolationAlgebra.pointProduct m points).coeff i := by
    simpa only [capacity,denominatorSource,vN,callResult,NLAToomDFSController.jumpState,relocateState] using hDW
  have hLow : ∀ x<B,vN.memory x=s.memory x := by
    intro x hx
    exact (hmN x (Or.inl hx)).trans (congrFun hmU x)
  refine ⟨9+(tn+1),vN,?_,rfl,hCacheN,hCN,hDN,hEN,hNN,hWordsN,hWordsD,?_,?_,?_,?_,by omega⟩
  · rw [execute_add,heU,Option.bind_some];exact heV
  · intro j hj
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory vN.memory queryBase r B
      hLow hQueryBefore j hj).trans (hQueries j hj)
  · intro x hx
    exact (hmN x hx).trans (congrFun hmU x)
  · intro i hi
    exact (hiN i (by omega)).trans (prepared_high k 0 1 i cacheAssignments s hi
      (by simp [cacheAssignments,destination]))
  · intro i hi
    exact (hrN i hi).trans (congrFun (prepared_registers k 0 1 cacheAssignments s) i)

end NLAFFTClientScalarCauchyQueryNumerator
