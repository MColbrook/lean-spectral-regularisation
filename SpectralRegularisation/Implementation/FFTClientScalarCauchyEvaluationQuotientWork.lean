module

/- Attributed higher-client port of ScalarCauchyEvaluationQuotientWork; original guarded
source SHA256 97df208e8bb84a147fe9f071ac66b6f539df2182b1c0e4927cf330e7453cfa62. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyEvaluationSecondWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyEvaluationQuotient
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAFFTClientScalarCauchyEvaluationProgram NLAFFTClientScalarCauchyEvaluationData NLAFFTClientScalarCauchyEvaluationMetadata
open NLAFFTClientScalarCauchyEvaluationSecond

structure Output (k m B ticks : ℕ) (points a b : ℕ→ℂ) (initial final : MachineState) : Prop where
  execution : execute (rootProgram k) ticks initial=some final
  halt : Halted (rootProgram k) final
  pc : final.pc=address k 11
  count : final.indices 0=samples m
  output : final.indices 16=outputBase k m B
  frontier : final.indices 17=finalEnd k m B
  denominator_output : final.indices 42319=denominatorValuesBase k m B
  values : ∀ j<samples m,readComplex final.memory (outputBase k m B) j=
    NLAScalarCauchyNumeratorAlgebra.cauchySum m points a b (NLAScalarCauchyExternalNodes.point (samples m) j)
  denominator_values : ∀ j<samples m,readComplex final.memory (denominatorValuesBase k m B) j=
    (NLAPolynomialInterpolationAlgebra.pointProduct m points).eval (NLAScalarCauchyExternalNodes.point (samples m) j)
  memory : ∀ x : ℕ,x<outputBase k m B ∨ finalEnd k m B≤x → final.memory x=initial.memory x
  indices : ∀ i : ℕ,42400 ≤ i → final.indices i=initial.indices i
  registers : ∀ i : ℕ,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤31*samples m+25

theorem quotient_correct (k m pointsBase leftBase rightBase B t0 : ℕ)
    (points a b : ℕ→ℂ) (hNorm : ∀ i<m,‖points i‖≤2) (initial s : MachineState)
    (hSecond : NLAFFTClientScalarCauchyEvaluationSecond.Output k m pointsBase leftBase rightBase B t0 points a b initial s) :
    ∃ ticks v,Output k m B ticks points a b s v := by
  let u:=prepared k 8 9 quotientAssignments s
  have heU : execute (rootProgram k) 10 s=some u :=
    setup_execution k 8 9 quotientAssignments (by decide) rfl s hSecond.pc
  have hmU : u.memory=s.memory:=prepared_memory k 8 9 quotientAssignments s
  obtain ⟨hGRaw,hArena,hN,hA,hD,hB⟩:=quotient_values k m pointsBase leftBase rightBase B s
    hSecond.geometry hSecond.savedNumerator hSecond.leaves hSecond.front hSecond.output
  have hGU : Geometry k m pointsBase leftBase rightBase B u :=
    geometry_transfer k m pointsBase leftBase rightBase B (run quotientAssignments s) u hGRaw (fun _ _=>rfl)
  have hFirstBefore : firstEnd k m B≤outputBase k m B:=arenaEnd_ge k (capacity m) (samples m) (firstEnd k m B)
  have hNumSpan : numeratorValuesBase k m B+2*samples m≤outputBase k m B :=
    (values_span k (capacity m) (samples m) (firstArena k m B)).trans hFirstBefore
  have hDenSpan : denominatorValuesBase k m B+2*samples m≤outputBase k m B :=
    values_span k (capacity m) (samples m) (firstEnd k m B)
  have hAway (j i : ℕ) (hi : i<m) : NLAScalarCauchyExternalNodes.point (samples m) j≠points i :=
    NLAScalarCauchyExternalNodes.point_away (samples m) j (points i) (hNorm i hi)
  have hDen (j : ℕ) (_ : j<samples m) :
      (NLAPolynomialInterpolationAlgebra.pointProduct m points).eval
        (NLAScalarCauchyExternalNodes.point (samples m) j)≠0 :=
    NLAScalarCauchyNumeratorAlgebra.denominator_ne_zero m points _ (hAway j)
  obtain ⟨tq,raw,heQ,hhQ,htQ,hpcQ,hCountQ,hValues,hmQ,hiQ,hrQ⟩:=
    NLAComplexQuotientArray.arrayProgram_correct (samples m) (numeratorValuesBase k m B)
      (denominatorValuesBase k m B) (outputBase k m B)
      (fun j=>(NLAScalarCauchyNumeratorAlgebra.numerator m points a b).eval
        (NLAScalarCauchyExternalNodes.point (samples m) j))
      (fun j=>(NLAPolynomialInterpolationAlgebra.pointProduct m points).eval
        (NLAScalarCauchyExternalNodes.point (samples m) j))
      (Or.inl hNumSpan) (Or.inl hDenSpan) hDen {u with pc:=0} rfl hN hA hD hB
      (by simpa only [hmU] using hSecond.numerator_values)
      (by simpa only [hmU] using hSecond.denominator_values)
  let v:=callResult k 9 10 raw
  have heV : execute (rootProgram k) (tq+1) u=some v :=
    execute_call k 9 10 NLAComplexQuotientArrayProgram.arrayProgram (by decide) rfl u raw rfl tq heQ hhQ
  have hGV : Geometry k m pointsBase leftBase rightBase B v :=
    geometry_high_transfer k m pointsBase leftBase rightBase B u v hGU (fun i hi=>hiQ i (by omega))
  have hVArena : v.indices 42324=outputBase k m B:=(hiQ 42324 (by decide)).trans hArena
  let f:=prepared k 10 11 returnAssignments v
  have heF : execute (rootProgram k) 5 v=some f :=
    setup_execution k 10 11 returnAssignments (by decide) rfl v rfl
  have hmF : f.memory=v.memory:=prepared_memory k 10 11 returnAssignments v
  obtain ⟨hCount,hOutput,hFrontier⟩:=return_values k m pointsBase leftBase rightBase B v hGV hVArena
  have hUDenom : u.indices 42319=denominatorValuesBase k m B := by
    simp [u,prepared,callResult,NLAToomDFSController.jumpState,relocateState,
      run,quotientAssignments,applyAssignment,destination,value,hSecond.output,hSecond.geometry.zero]
  have hVDenom : v.indices 42319=denominatorValuesBase k m B:=(hiQ 42319 (by decide)).trans hUDenom
  have hFDenom : f.indices 42319=denominatorValuesBase k m B :=
    (prepared_index k 10 11 42319 returnAssignments v (by simp [returnAssignments,destination])).trans hVDenom
  have hLow : ∀ x<outputBase k m B,f.memory x=s.memory x := by
    intro x hx
    exact (congrFun hmF x).trans ((hmQ x (Or.inl hx)).trans (congrFun hmU x))
  refine ⟨10+(tq+1)+5,f,?_,root_halted k f rfl,rfl,hCount,hOutput,hFrontier,hFDenom,?_,?_,?_,?_,?_,by omega⟩
  · rw [execute_add,execute_add,heU,Option.bind_some,heV,Option.bind_some];exact heF
  · intro j hj
    have h:=hValues j hj
    rw [NLAScalarCauchyNumeratorAlgebra.numerator_div_denominator m points a b _ (hAway j)] at h
    exact (congrArg (fun memory=>readComplex memory (outputBase k m B) j) hmF).trans h
  · intro j hj
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory f.memory
      (denominatorValuesBase k m B) (samples m) (outputBase k m B) hLow hDenSpan j hj).trans
        (hSecond.denominator_values j hj)
  · intro x hx
    exact (congrFun hmF x).trans ((hmQ x hx).trans (congrFun hmU x))
  · intro i hi
    exact (prepared_high k 10 11 i returnAssignments v hi (by simp [returnAssignments,destination])).trans
      ((hiQ i (by omega)).trans (prepared_high k 8 9 i quotientAssignments s hi
        (by simp [quotientAssignments,destination])))
  · intro i hi
    exact (congrFun (prepared_registers k 10 11 returnAssignments v) i).trans
      ((hrQ i (by omega)).trans (congrFun (prepared_registers k 8 9 quotientAssignments s) i))

end NLAFFTClientScalarCauchyEvaluationQuotient
