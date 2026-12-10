module

/- Attributed actual arbitrary-query cofactor consumer port of ScalarCauchyQueryPrefixWork;
original source SHA256 30e1d47b55728f755f6c9d79195d72b43b3cad1277b83325011ff6efd73f4830.
Actual polynomial calls use the verified fixed32 FFT backend. The internal compile-time
radix threshold is 32; every runtime dimension, independent rank, zero dimension, repeated
query, source span, Away premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyQueryNumeratorWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyQueryPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAFFTClientScalarCauchyQueryProgram NLAFFTClientScalarCauchyQueryData NLAFFTClientScalarCauchyQueryMetadata

structure Output (k m r pointsBase leftBase rightBase queryBase B ticks : ℕ) (points a b z : ℕ→ℂ)
    (initial final : MachineState) : Prop where
  execution : execute (rootProgram k) ticks initial=some final
  pc : final.pc=address k 3
  geometry : Geometry k m r pointsBase leftBase rightBase queryBase B final
  arguments : final.indices 0=capacity m ∧ final.indices 1=r ∧
    final.indices 15=numeratorSource k m B ∧ final.indices 16=queryBase ∧ final.indices 17=firstArena k m B
  numerator_words : ∀ i<capacity m,readComplex final.memory (numeratorSource k m B) i=
    (NLAScalarCauchyNumeratorAlgebra.numerator m points a b).coeff i
  denominator_words : ∀ i<capacity m,readComplex final.memory (denominatorSource k m B) i=
    (NLAPolynomialInterpolationAlgebra.pointProduct m points).coeff i
  query_words : ∀ j<r,readComplex final.memory queryBase j=z j
  memory : ∀ x : ℕ,x<B ∨ firstArena k m B≤x → final.memory x=initial.memory x
  indices : ∀ i : ℕ,42400 ≤ i → final.indices i=initial.indices i
  registers : ∀ i : ℕ,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤26*m+NLAFFTClientPolynomialWeightedTreeExecution.treeClock k m+25+25

theorem prefix_correct (k m r pointsBase leftBase rightBase queryBase B : ℕ) (hk : 32≤k)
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
  obtain ⟨tn,vN,hFront⟩:=NLAFFTClientScalarCauchyQueryNumerator.front_correct k m r pointsBase leftBase rightBase queryBase B hk
    points a b z s hp hInput hCount hQuery hPointsBefore hLeftBefore hRightBefore hQueryBefore
    hPoints hLeft hRight hQueries
  let f:=prepared k 2 3 (firstAssignments k) vN
  have heF : execute (rootProgram k) 15 vN=some f :=
    setup_execution k 2 3 (firstAssignments k) (by decide) rfl vN hFront.pc
  obtain ⟨hGeomRaw,hN,hM,hP,hS,hB⟩:=first_values k m r pointsBase leftBase rightBase queryBase B vN
    hFront.cache hFront.capacityPointer hFront.denominatorPointer hFront.numeratorPointer hFront.endPointer
  have hGeom : Geometry k m r pointsBase leftBase rightBase queryBase B f :=
    geometry_transfer k m r pointsBase leftBase rightBase queryBase B (run (firstAssignments k) vN) f hGeomRaw (fun _ _=>rfl)
  have hmF : f.memory=vN.memory:=prepared_memory k 2 3 (firstAssignments k) vN
  refine ⟨tn+15,f,?_,rfl,hGeom,⟨hN,hM,hP,hS,hB⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [execute_add,hFront.execution,Option.bind_some];exact heF
  · intro i hi
    exact (congrArg (fun memory=>readComplex memory (numeratorSource k m B) i) hmF).trans (hFront.numerator_words i hi)
  · intro i hi
    exact (congrArg (fun memory=>readComplex memory (denominatorSource k m B) i) hmF).trans (hFront.denominator_words i hi)
  · intro j hj
    exact (congrArg (fun memory=>readComplex memory queryBase j) hmF).trans (hFront.query_words j hj)
  · intro x hx
    exact (congrFun hmF x).trans (hFront.memory x hx)
  · intro i hi
    exact (prepared_high k 2 3 i (firstAssignments k) vN hi (by simp [firstAssignments,destination])).trans (hFront.indices i hi)
  · intro i hi
    exact (congrFun (prepared_registers k 2 3 (firstAssignments k) vN) i).trans (hFront.registers i hi)
  · have ht:=hFront.clock;omega

end NLAFFTClientScalarCauchyQueryPrefix
