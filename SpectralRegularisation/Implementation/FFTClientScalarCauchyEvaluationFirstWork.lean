module

/- Attributed higher-client port of ScalarCauchyEvaluationFirstWork; original guarded source
SHA256 ff0d9e323ac0968c0ab6b4bd328ca7fcced369e4a7cc9ecaaf48906f54ec2d76. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyEvaluationMPMetadataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyEvaluationFirst
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAFFTClientScalarCauchyEvaluationProgram NLAFFTClientScalarCauchyEvaluationData NLAFFTClientScalarCauchyEvaluationMetadata

structure Output (k m pointsBase leftBase rightBase B ticks : ℕ) (points a b : ℕ→ℂ)
    (initial final : MachineState) : Prop where
  execution : execute (rootProgram k) ticks initial=some final
  pc : final.pc=address k 6
  geometry : Geometry k m pointsBase leftBase rightBase B final
  leaves : final.indices 2605=2^Nat.clog 2 (samples m)
  front : final.indices 2616=NLAFFTClientMultipointAllocationResult.compactFront k (samples m) (firstArena k m B)
  output : final.indices 2636=numeratorValuesBase k m B
  numerator_values : ∀ j<samples m,readComplex final.memory (numeratorValuesBase k m B) j=
    (NLAScalarCauchyNumeratorAlgebra.numerator m points a b).eval (NLAScalarCauchyExternalNodes.point (samples m) j)
  denominator_words : ∀ i<capacity m,readComplex final.memory (denominatorSource k m B) i=
    (NLAPolynomialInterpolationAlgebra.pointProduct m points).coeff i
  node_words : ∀ j<samples m,readComplex final.memory (nodeBase k m B) j=
    NLAScalarCauchyExternalNodes.point (samples m) j
  memory : ∀ x : ℕ,x<firstArena k m B ∨ firstEnd k m B≤x → final.memory x=initial.memory x
  indices : ∀ i : ℕ,42400 ≤ i → final.indices i=initial.indices i
  registers : ∀ i : ℕ,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientPolynomialMultipointExecution.multipointClock k (capacity m) (samples m)+7

theorem first_correct (k m pointsBase leftBase rightBase B : ℕ) (hk : 32 ≤ k)
    (points a b : ℕ→ℂ) (s : MachineState) (hp : s.pc=address k 4)
    (hGeometry : Geometry k m pointsBase leftBase rightBase B s)
    (hNumerator : ∀ i<capacity m,readComplex s.memory (numeratorSource k m B) i=
      (NLAScalarCauchyNumeratorAlgebra.numerator m points a b).coeff i)
    (hDenominator : ∀ i<capacity m,readComplex s.memory (denominatorSource k m B) i=
      (NLAPolynomialInterpolationAlgebra.pointProduct m points).coeff i)
    (hNodes : ∀ j<samples m,readComplex s.memory (nodeBase k m B) j=
      NLAScalarCauchyExternalNodes.point (samples m) j) :
    ∃ ticks v,Output k m pointsBase leftBase rightBase B ticks points a b s v := by
  let u:=prepared k 4 5 numeratorAssignments s
  have heU : execute (rootProgram k) 6 s=some u :=
    setup_execution k 4 5 numeratorAssignments (by decide) rfl s hp
  have hmU : u.memory=s.memory:=prepared_memory k 4 5 numeratorAssignments s
  have hGU : Geometry k m pointsBase leftBase rightBase B u := by
    apply geometry_transfer k m pointsBase leftBase rightBase B (run numeratorAssignments {s with pc:=0}) u
    · exact geometry_run k m pointsBase leftBase rightBase B {s with pc:=0}
        (geometry_transfer k m pointsBase leftBase rightBase B s _ hGeometry (fun _ _=>rfl))
        numeratorAssignments (by simp [geometryAddresses,numeratorAssignments,destination])
    · intro _ _;rfl
  obtain ⟨hN,hM,hP,hS,hB⟩:=numerator_values k m pointsBase leftBase rightBase B {s with pc:=0}
    (geometry_transfer k m pointsBase leftBase rightBase B s _ hGeometry (fun _ _=>rfl))
  have hBeforeP : numeratorSource k m B+2*capacity m≤firstArena k m B := by
    have h:=(root_table_ends k m B).2
    change numeratorSource k m B+2*capacity m≤nodeBase k m B at h
    unfold firstArena;omega
  obtain ⟨tm,raw,heM,hhM,hpcM,htM,hLeaves,hFront,hOut,hOutStart,hOutEnd,hFrontEnd,hValues,hmM,hiM,hrM⟩:=
    NLAFFTClientMultipointAllocationResult.multipointProgram_allocated k (capacity m) (samples m)
      (numeratorSource k m B) (nodeBase k m B) (firstArena k m B) hk
      (NLAScalarCauchyNumeratorAlgebra.numerator m points a b)
      (NLAScalarCauchyExternalNodes.point (samples m)) (numerator_degree m points a b)
      hBeforeP le_rfl {u with pc:=0} rfl hN hM hP hS hB
      (by simpa only [hmU] using hNumerator) (by simpa only [hmU] using hNodes)
  let f:=callResult k 5 6 raw
  have heF : execute (rootProgram k) (tm+1) u=some f :=
    execute_call k 5 6 (NLAFFTClientPolynomialMultipointProgram.rootProgram k) (by decide) rfl u raw rfl tm heM hhM
  have hLow : ∀ x<firstArena k m B,f.memory x=s.memory x := by
    intro x hx
    exact (hmM x (Or.inl hx)).trans (congrFun hmU x)
  have hDSpan : denominatorSource k m B+2*capacity m≤firstArena k m B := by
    have h:=(root_table_ends k m B).1
    change denominatorSource k m B+2*capacity m≤nodeBase k m B at h
    unfold firstArena;omega
  refine ⟨6+(tm+1),f,?_,rfl,?_,hLeaves,hFront,hOut,?_,?_,?_,?_,?_,?_,by omega⟩
  · rw [execute_add,heU,Option.bind_some];exact heF
  · exact geometry_high_transfer k m pointsBase leftBase rightBase B u f hGU (fun i hi=>hiM i (by omega))
  · simpa only [hOut,numeratorValuesBase,f,callResult,NLAToomDFSController.jumpState,relocateState] using hValues
  · intro i hi
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory f.memory
      (denominatorSource k m B) (capacity m) (firstArena k m B) hLow hDSpan i hi).trans (hDenominator i hi)
  · intro j hj
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory f.memory
      (nodeBase k m B) (samples m) (firstArena k m B) hLow le_rfl j hj).trans (hNodes j hj)
  · intro x hx
    exact (hmM x hx).trans (congrFun hmU x)
  · intro i hi
    exact (hiM i (by omega)).trans (prepared_high k 4 5 i numeratorAssignments s hi
      (by simp [numeratorAssignments,destination]))
  · intro i hi
    exact (hrM i hi).trans (congrFun (prepared_registers k 4 5 numeratorAssignments s) i)

end NLAFFTClientScalarCauchyEvaluationFirst
