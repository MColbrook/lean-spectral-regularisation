module

/- Attributed actual arbitrary-query cofactor consumer port of ScalarCauchyQueryFirstWork;
original source SHA256 32895c3889501e008549dbb7d34a386902fade9d1840f792c96b9d2d385e5c0a.
Actual polynomial calls use the verified fixed32 FFT backend. The internal compile-time
radix threshold is 32; every runtime dimension, independent rank, zero dimension, repeated
query, source span, Away premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyQueryMPMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyQueryFirst
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAFFTClientScalarCauchyQueryProgram NLAFFTClientScalarCauchyQueryData NLAFFTClientScalarCauchyQueryMetadata

structure Output (k m r pointsBase leftBase rightBase queryBase B ticks : ℕ) (points a b z : ℕ→ℂ)
    (initial final : MachineState) : Prop where
  execution : execute (rootProgram k) ticks initial=some final
  pc : final.pc=address k 4
  geometry : Geometry k m r pointsBase leftBase rightBase queryBase B final
  leaves : final.indices 2605=2^Nat.clog 2 r
  front : final.indices 2616=NLAFFTClientMultipointAllocationResult.compactFront k r (firstArena k m B)
  output : final.indices 2636=numeratorValuesBase k m r B
  numerator_values : ∀ j<r,readComplex final.memory (numeratorValuesBase k m r B) j=
    (NLAScalarCauchyNumeratorAlgebra.numerator m points a b).eval (z j)
  denominator_words : ∀ i<capacity m,readComplex final.memory (denominatorSource k m B) i=
    (NLAPolynomialInterpolationAlgebra.pointProduct m points).coeff i
  node_words : ∀ j<r,readComplex final.memory queryBase j=z j
  queryBefore : queryBase+2*r≤firstArena k m B
  memory : ∀ x : ℕ,x<firstArena k m B ∨ firstEnd k m r B≤x → final.memory x=initial.memory x
  indices : ∀ i : ℕ,42400 ≤ i → final.indices i=initial.indices i
  registers : ∀ i : ℕ,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientPolynomialMultipointExecution.multipointClock k (capacity m) r+1

theorem first_correct (k m r pointsBase leftBase rightBase queryBase B t0 : ℕ) (hk : 32≤k)
    (points a b z : ℕ→ℂ) (initial s : MachineState)
    (hQueryBefore : queryBase+2*r≤B)
    (hPrefix : NLAFFTClientScalarCauchyQueryPrefix.Output k m r pointsBase leftBase rightBase queryBase B t0 points a b z initial s) :
    ∃ ticks v,Output k m r pointsBase leftBase rightBase queryBase B ticks points a b z s v := by
  obtain ⟨hN,hM,hP,hS,hB⟩:=hPrefix.arguments
  have hBeforeP : numeratorSource k m B+2*capacity m≤firstArena k m B := (root_table_ends k m B).2
  have hBeforeQuery : queryBase+2*r≤firstArena k m B:=hQueryBefore.trans (firstArena_ge k m B)
  obtain ⟨tm,raw,heM,hhM,hpcM,htM,hLeaves,hFront,hOut,hOutStart,hOutEnd,hFrontEnd,hValues,hmM,hiM,hrM⟩:=
    NLAFFTClientMultipointAllocationResult.multipointProgram_allocated k (capacity m) r
      (numeratorSource k m B) queryBase (firstArena k m B) hk
      (NLAScalarCauchyNumeratorAlgebra.numerator m points a b) z (numerator_degree m points a b)
      hBeforeP hBeforeQuery {s with pc:=0} rfl hN hM hP hS hB hPrefix.numerator_words hPrefix.query_words
  let f:=callResult k 3 4 raw
  have heF : execute (rootProgram k) (tm+1) s=some f :=
    execute_call k 3 4 (NLAFFTClientPolynomialMultipointProgram.rootProgram k) (by decide) rfl s raw hPrefix.pc tm heM hhM
  have hLow : ∀ x<firstArena k m B,f.memory x=s.memory x := by
    intro x hx
    exact hmM x (Or.inl hx)
  have hDSpan : denominatorSource k m B+2*capacity m≤firstArena k m B := (root_table_ends k m B).1
  refine ⟨tm+1,f,heF,rfl,?_,hLeaves,hFront,hOut,?_,?_,?_,hBeforeQuery,?_,?_,?_,by omega⟩
  · exact geometry_high_transfer k m r pointsBase leftBase rightBase queryBase B s f hPrefix.geometry (fun i hi=>hiM i (by omega))
  · simpa only [hOut,numeratorValuesBase,f,callResult,NLAToomDFSController.jumpState,relocateState] using hValues
  · intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory f.memory
      (denominatorSource k m B) (capacity m) (firstArena k m B) hLow hDSpan i hi).trans (hPrefix.denominator_words i hi)
  · intro j hj
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory f.memory
      queryBase r (firstArena k m B) hLow hBeforeQuery j hj).trans (hPrefix.query_words j hj)
  · intro x hx
    exact hmM x hx
  · intro i hi
    exact hiM i (by omega)
  · intro i hi
    exact hrM i hi

end NLAFFTClientScalarCauchyQueryFirst
