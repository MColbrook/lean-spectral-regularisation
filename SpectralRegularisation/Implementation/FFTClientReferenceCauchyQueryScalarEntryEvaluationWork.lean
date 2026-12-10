module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryScalarEntryEvaluationWork; original source SHA256
7df4b3c3b729aa59d403c77ec3e4fd989b439a68075f2f7f01bc8e474aea94f3. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryScalarEntryRightWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryScalarEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree NLAFFTClientReferenceCauchyQueryLayout

structure EvaluationOutput (radix n k r row column lambda left right B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (scalarEntryProgram radix) ticks initial=some final
  pc : final.pc=address radix 7
  geometry : Geometry n k r row column lambda left right B final
  output : final.indices 16=NLAFFTClientScalarCauchyQueryData.outputBase radix n r (scratch n k r B)
  endAddress : final.indices 17=NLAFFTClientScalarCauchyQueryData.finalEnd radix n r (scratch n k r B)
  denominator : final.indices 42319=NLAFFTClientScalarCauchyQueryData.denominatorValuesBase radix n r (scratch n k r B)
  lower : scratch n k r B≤NLAFFTClientScalarCauchyQueryData.outputBase radix n r (scratch n k r B)
  values : ∀ j,j<r →
    readComplex final.memory (NLAFFTClientScalarCauchyQueryData.outputBase radix n r (scratch n k r B)) j=
      NLAScalarCauchyNumeratorAlgebra.cauchySum n (readComplex initial.memory lambda)
        (readComplex initial.memory (gatherLeft n k r B)) (readComplex initial.memory (gatherRight n k r B))
        (readComplex initial.memory (initial.indices 44001) j)
  denominators : ∀ j,j<r →
    readComplex final.memory (NLAFFTClientScalarCauchyQueryData.denominatorValuesBase radix n r (scratch n k r B)) j=
      (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex initial.memory lambda)).eval
        (readComplex initial.memory (initial.indices 44001) j)
  memory : ∀ x,x<scratch n k r B ∨ NLAFFTClientScalarCauchyQueryData.finalEnd radix n r (scratch n k r B)≤x →
    final.memory x=initial.memory x
  indices : ∀ i,43700 ≤ i → final.indices i=initial.indices i
  reals : ∀ i,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientScalarCauchyQueryRoot.clock radix n r+9

theorem evaluation_correct (radix n k r row column lambda left right B : ℕ) (hRadix : 32≤radix)
    (initial : MachineState) (hp : initial.pc=address radix 5)
    (h : Geometry n k r row column lambda left right B initial)
    (hLambda : lambda+2*n≤B) (hQueryBefore : initial.indices 44001+2*r≤B)
    (hAway : ∀ j<r,∀ i<n,readComplex initial.memory (initial.indices 44001) j≠readComplex initial.memory lambda i) :
    ∃ ticks final,EvaluationOutput radix n k r row column lambda left right B ticks initial final := by
  let u:=prepared radix 5 6 scalarAssignments initial
  have hSetup : execute (scalarEntryProgram radix) 8 initial=some u :=
    setup_execution radix 5 6 scalarAssignments (by decide) rfl initial hp
  have hUMemory : u.memory=initial.memory:=prepared_memory radix 5 6 scalarAssignments initial
  have hG : Geometry n k r row column lambda left right B u:=geometry_prepared radix 5 6
    n k r row column lambda left right B initial h scalarAssignments (Or.inr (Or.inr (Or.inl rfl)))
  have hInitial0 : Geometry n k r row column lambda left right B {initial with pc:=0}:=
    geometry_transfer n k r row column lambda left right B initial _ h (fun _ _=>rfl)
  have hInput0:=scalar_values n k r row column lambda left right B {initial with pc:=0} hInitial0
  have hInput : NLAFFTClientScalarCauchyNumeratorSetup.Inputs n lambda (gatherLeft n k r B) (gatherRight n k r B)
      (scratch n k r B) {u with pc:=0} := by
    constructor
    · rw [prepared_index];exact hInput0.count
    · rw [prepared_index];exact hInput0.nodes
    · rw [prepared_index];exact hInput0.left
    · rw [prepared_index];exact hInput0.right
    · rw [prepared_index];exact hInput0.arena
  have hCount : u.indices 42105=r := by
    simp [u,prepared,callResult,NLAToomDFSController.jumpState,relocateState,run,
      scalarAssignments,applyAssignment,destination,value,h.samplesArg,h.zero,samples]
  have hQuery : u.indices 42106=initial.indices 44001 := by
    simp [u,prepared,callResult,NLAToomDFSController.jumpState,relocateState,run,
      scalarAssignments,applyAssignment,destination,value,h.zero]
  have hEnds:=gather_sources_before_scratch n k r B
  have hBefore : lambda+2*n≤scratch n k r B := by
    have hGap:=gather_after_shift_gap n k r B
    dsimp only [scratch,gatherRight]
    omega
  have hBeforeQuery : initial.indices 44001+2*r≤scratch n k r B := by
    have hGap:=gather_after_shift_gap n k r B
    dsimp only [scratch,gatherRight]
    omega
  obtain ⟨tc,raw,hRun,hHalt,_hPc,hClock,_hCount,hOutput,hEnd,hP0,hLower,hValues,hP0Values,hMemory,hIndex,hReal⟩:=
    NLAFFTClientScalarCauchyQueryRoot.rootProgram_correct radix n r lambda (gatherLeft n k r B)
      (gatherRight n k r B) (initial.indices 44001) (scratch n k r B) hRadix
      (readComplex initial.memory lambda) (readComplex initial.memory (gatherLeft n k r B))
      (readComplex initial.memory (gatherRight n k r B)) (readComplex initial.memory (initial.indices 44001))
      hAway {u with pc:=0} rfl hInput hCount hQuery hBefore hEnds.1 hEnds.2 hBeforeQuery
      (by intro i _;change readComplex u.memory lambda i=_;rw [hUMemory])
      (by intro i _;change readComplex u.memory (gatherLeft n k r B) i=_;rw [hUMemory])
      (by intro i _;change readComplex u.memory (gatherRight n k r B) i=_;rw [hUMemory])
      (by intro j _;change readComplex u.memory (initial.indices 44001) j=_;rw [hUMemory])
  let final:=callResult radix 6 7 raw
  have hCall : execute (scalarEntryProgram radix) (tc+1) u=some final :=
    execute_call radix 6 7 (NLAFFTClientScalarCauchyQueryProgram.rootProgram radix) (by decide) rfl u raw rfl tc hRun hHalt
  have hGF : Geometry n k r row column lambda left right B final :=
    geometry_transfer n k r row column lambda left right B u final hG (by
      intro i hi;simp [geometryAddresses] at hi;exact hIndex i (by omega))
  refine ⟨8+(tc+1),final,?_,rfl,hGF,hOutput,hEnd,hP0,hLower,hValues,hP0Values,?_,?_,?_,by omega⟩
  · rw [execute_add,hSetup,Option.bind_some];exact hCall
  · intro x hx
    exact (hMemory x hx).trans (congrFun hUMemory x)
  · intro i hi
    exact (hIndex i (by omega)).trans (prepared_high radix 5 6 scalarAssignments initial i (by
      intro a ha;have hh : ∀ a∈scalarAssignments,destination a<43700:=by simp [scalarAssignments,destination]
      have hha:=hh a ha;omega))
  · intro i hi
    exact (hReal i hi).trans (congrFun (prepared_reals radix 5 6 scalarAssignments initial) i)

end NLAFFTClientReferenceCauchyQueryScalarEntry
