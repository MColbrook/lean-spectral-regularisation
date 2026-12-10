module

/- Attributed higher-client port of ReferenceCauchyPencilScalarEntryEvaluationWork; original
guarded source SHA256 8e4b1d50b4c2040c06fd5e675dd98d140d4d560d7b90277de6fbad6d18dccf4b.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilScalarEntryRightWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilScalarEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree NLAReferenceCauchyPencilLayout

structure EvaluationOutput (radix n k row column lambda left right B ticks : ℕ)
    (initial final : MachineState) : Prop where
  execution : execute (scalarEntryProgram radix) ticks initial=some final
  pc : final.pc=address radix 7
  geometry : Geometry n k row column lambda left right B final
  output : final.indices 16=NLAFFTClientScalarCauchyEvaluationData.outputBase radix n (scratch n k B)
  endAddress : final.indices 17=NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n (scratch n k B)
  denominator : final.indices 42319=NLAFFTClientScalarCauchyEvaluationMetadata.denominatorValuesBase radix n (scratch n k B)
  lower : scratch n k B≤NLAFFTClientScalarCauchyEvaluationData.outputBase radix n (scratch n k B)
  values : ∀ j,j<n+1 →
    readComplex final.memory (NLAFFTClientScalarCauchyEvaluationData.outputBase radix n (scratch n k B)) j=
      NLAScalarCauchyNumeratorAlgebra.cauchySum n (readComplex initial.memory lambda)
        (readComplex initial.memory (gatherLeft n k B)) (readComplex initial.memory (gatherRight n k B))
        (NLAScalarCauchyExternalNodes.point (n+1) j)
  denominators : ∀ j,j<n+1 →
    readComplex final.memory (NLAFFTClientScalarCauchyEvaluationMetadata.denominatorValuesBase radix n (scratch n k B)) j=
      (NLAPolynomialInterpolationAlgebra.pointProduct n (readComplex initial.memory lambda)).eval
        (NLAScalarCauchyExternalNodes.point (n+1) j)
  memory : ∀ x,x<scratch n k B ∨ NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n (scratch n k B)≤x →
    final.memory x=initial.memory x
  indices : ∀ i,43700 ≤ i → final.indices i=initial.indices i
  reals : ∀ i,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientScalarCauchyEvaluationRoot.clock radix n+7

theorem evaluation_correct (radix n k row column lambda left right B : ℕ) (hRadix : 32≤radix)
    (initial : MachineState) (hp : initial.pc=address radix 5)
    (h : Geometry n k row column lambda left right B initial)
    (hLambda : lambda+2*n≤B) (hNorm : ∀ i,i<n → ‖readComplex initial.memory lambda i‖≤2) :
    ∃ ticks final,EvaluationOutput radix n k row column lambda left right B ticks initial final := by
  let u:=prepared radix 5 6 scalarAssignments initial
  have hSetup : execute (scalarEntryProgram radix) 6 initial=some u :=
    setup_execution radix 5 6 scalarAssignments (by decide) rfl initial hp
  have hUMemory : u.memory=initial.memory:=prepared_memory radix 5 6 scalarAssignments initial
  have hUReals : u.registers=initial.registers:=prepared_reals radix 5 6 scalarAssignments initial
  have hG : Geometry n k row column lambda left right B u:=geometry_prepared radix 5 6
    n k row column lambda left right B initial h scalarAssignments (Or.inr (Or.inr (Or.inl rfl)))
  have hInitial0 : Geometry n k row column lambda left right B {initial with pc:=0}:=
    geometry_transfer n k row column lambda left right B initial _ h (fun _ _=>rfl)
  have hInput0:=scalar_values n k row column lambda left right B {initial with pc:=0} hInitial0
  have hInput : NLAFFTClientScalarCauchyNumeratorSetup.Inputs n lambda (gatherLeft n k B) (gatherRight n k B)
      (scratch n k B) {u with pc:=0} := by
    constructor
    · rw [prepared_index];exact hInput0.count
    · rw [prepared_index];exact hInput0.nodes
    · rw [prepared_index];exact hInput0.left
    · rw [prepared_index];exact hInput0.right
    · rw [prepared_index];exact hInput0.arena
  have hEnds:=gather_sources_before_scratch n k B
  have hBefore : lambda+2*n≤scratch n k B := by
    have hGap:=gather_after_shift_gap n k B
    dsimp only [scratch,gatherRight]
    omega
  obtain ⟨tc,raw,hRun,hHalt,_hPc,hClock,_hCount,hOutput,hEnd,hP0,hLower,hValues,hP0Values,hMemory,hIndex,hReal⟩:=
    NLAFFTClientScalarCauchyEvaluationRoot.rootProgram_correct radix n lambda (gatherLeft n k B)
      (gatherRight n k B) (scratch n k B) hRadix
      (readComplex initial.memory lambda) (readComplex initial.memory (gatherLeft n k B))
      (readComplex initial.memory (gatherRight n k B)) hNorm {u with pc:=0} rfl hInput hBefore hEnds.1 hEnds.2
      (by intro i _;change readComplex u.memory lambda i=_;rw [hUMemory])
      (by intro i _;change readComplex u.memory (gatherLeft n k B) i=_;rw [hUMemory])
      (by intro i _;change readComplex u.memory (gatherRight n k B) i=_;rw [hUMemory])
  let final:=callResult radix 6 7 raw
  have hCall : execute (scalarEntryProgram radix) (tc+1) u=some final :=
    execute_call radix 6 7 (NLAFFTClientScalarCauchyEvaluationProgram.rootProgram radix) (by decide) rfl u raw rfl tc hRun hHalt
  have hGF : Geometry n k row column lambda left right B final := by
    apply geometry_transfer n k row column lambda left right B u final hG
    intro i hi
    exact hIndex i (by simp [geometryAddresses] at hi;omega)
  refine ⟨6+(tc+1),final,?_,rfl,hGF,hOutput,hEnd,hP0,hLower,hValues,hP0Values,?_,?_,?_,by omega⟩
  · rw [execute_add,hSetup,Option.bind_some];exact hCall
  · intro x hx
    exact (hMemory x hx).trans (congrFun hUMemory x)
  · intro i hi
    apply (hIndex i (by omega)).trans
    change u.indices i=initial.indices i
    apply prepared_high
    intro a ha
    have hd : ∀ a∈scalarAssignments,destination a<43700:=by simp [scalarAssignments,destination]
    have hda:=hd a ha
    omega
  · intro i hi
    exact (hReal i hi).trans (congrFun hUReals i)

end NLAFFTClientReferenceCauchyPencilScalarEntry
