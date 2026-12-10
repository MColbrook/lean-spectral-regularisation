module

/- Attributed actual arbitrary-query cofactor consumer port of
ScalarCauchyQueryQuotientWork; original source SHA256
e93dd68f6701dc7e1cb176653dd38a80335687bd8487da9121889802ba9a1c99. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyQuerySecondWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyQueryQuotient
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAFFTClientScalarCauchyQueryProgram NLAFFTClientScalarCauchyQueryData NLAFFTClientScalarCauchyQueryMetadata
open NLAFFTClientScalarCauchyQuerySecond

structure Output (k m r B ticks : ℕ) (points a b z : ℕ→ℂ) (initial final : MachineState) : Prop where
  execution : execute (rootProgram k) ticks initial=some final
  halt : Halted (rootProgram k) final
  pc : final.pc=address k 9
  count : final.indices 0=r
  output : final.indices 16=outputBase k m r B
  frontier : final.indices 17=finalEnd k m r B
  denominator_output : final.indices 42319=denominatorValuesBase k m r B
  values : ∀ j<r,readComplex final.memory (outputBase k m r B) j=
    NLAScalarCauchyNumeratorAlgebra.cauchySum m points a b (z j)
  denominator_values : ∀ j<r,readComplex final.memory (denominatorValuesBase k m r B) j=
    (NLAPolynomialInterpolationAlgebra.pointProduct m points).eval (z j)
  memory : ∀ x : ℕ,x<outputBase k m r B ∨ finalEnd k m r B≤x → final.memory x=initial.memory x
  indices : ∀ i : ℕ,42400 ≤ i → final.indices i=initial.indices i
  registers : ∀ i : ℕ,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤31*r+25

theorem quotient_correct (k m r pointsBase leftBase rightBase queryBase B t0 : ℕ)
    (points a b z : ℕ→ℂ) (hAway : ∀ j<r,∀ i<m,z j≠points i) (initial s : MachineState)
    (hSecond : NLAFFTClientScalarCauchyQuerySecond.Output k m r pointsBase leftBase rightBase queryBase B t0 points a b z initial s) :
    ∃ ticks v,Output k m r B ticks points a b z s v := by
  let u:=prepared k 6 7 quotientAssignments s
  have heU : execute (rootProgram k) 10 s=some u :=
    setup_execution k 6 7 quotientAssignments (by decide) rfl s hSecond.pc
  have hmU : u.memory=s.memory:=prepared_memory k 6 7 quotientAssignments s
  obtain ⟨hGRaw,hArena,hN,hA,hD,hB⟩:=quotient_values k m r pointsBase leftBase rightBase queryBase B s
    hSecond.geometry hSecond.savedNumerator hSecond.leaves hSecond.front hSecond.output
  have hGU : Geometry k m r pointsBase leftBase rightBase queryBase B u :=
    geometry_transfer k m r pointsBase leftBase rightBase queryBase B (run quotientAssignments s) u hGRaw (fun _ _=>rfl)
  have hFirstBefore : firstEnd k m r B≤outputBase k m r B:=arenaEnd_ge k (capacity m) (r) (firstEnd k m r B)
  have hNumSpan : numeratorValuesBase k m r B+2*r≤outputBase k m r B :=
    (values_span k (capacity m) (r) (firstArena k m B)).trans hFirstBefore
  have hDenSpan : denominatorValuesBase k m r B+2*r≤outputBase k m r B :=
    values_span k (capacity m) (r) (firstEnd k m r B)
  have hDen (j : ℕ) (hj : j<r) :
      (NLAPolynomialInterpolationAlgebra.pointProduct m points).eval
        (z j)≠0 :=
    NLAScalarCauchyNumeratorAlgebra.denominator_ne_zero m points _ (hAway j hj)
  obtain ⟨tq,raw,heQ,hhQ,htQ,hpcQ,hCountQ,hValues,hmQ,hiQ,hrQ⟩:=
    NLAComplexQuotientArray.arrayProgram_correct (r) (numeratorValuesBase k m r B)
      (denominatorValuesBase k m r B) (outputBase k m r B)
      (fun j=>(NLAScalarCauchyNumeratorAlgebra.numerator m points a b).eval
        (z j))
      (fun j=>(NLAPolynomialInterpolationAlgebra.pointProduct m points).eval
        (z j))
      (Or.inl hNumSpan) (Or.inl hDenSpan) hDen {u with pc:=0} rfl hN hA hD hB
      (by simpa only [hmU] using hSecond.numerator_values)
      (by simpa only [hmU] using hSecond.denominator_values)
  let v:=callResult k 7 8 raw
  have heV : execute (rootProgram k) (tq+1) u=some v :=
    execute_call k 7 8 NLAComplexQuotientArrayProgram.arrayProgram (by decide) rfl u raw rfl tq heQ hhQ
  have hGV : Geometry k m r pointsBase leftBase rightBase queryBase B v :=
    geometry_high_transfer k m r pointsBase leftBase rightBase queryBase B u v hGU (fun i hi=>hiQ i (by omega))
  have hVArena : v.indices 42324=outputBase k m r B:=(hiQ 42324 (by decide)).trans hArena
  let f:=prepared k 8 9 returnAssignments v
  have heF : execute (rootProgram k) 5 v=some f :=
    setup_execution k 8 9 returnAssignments (by decide) rfl v rfl
  have hmF : f.memory=v.memory:=prepared_memory k 8 9 returnAssignments v
  obtain ⟨hCount,hOutput,hFrontier⟩:=return_values k m r pointsBase leftBase rightBase queryBase B v hGV hVArena
  have hUDenom : u.indices 42319=denominatorValuesBase k m r B := by
    simp [u,prepared,callResult,NLAToomDFSController.jumpState,relocateState,
      run,quotientAssignments,applyAssignment,destination,value,hSecond.output,hSecond.geometry.zero]
  have hVDenom : v.indices 42319=denominatorValuesBase k m r B:=(hiQ 42319 (by decide)).trans hUDenom
  have hFDenom : f.indices 42319=denominatorValuesBase k m r B :=
    (prepared_index k 8 9 42319 returnAssignments v (by simp [returnAssignments,destination])).trans hVDenom
  have hLow : ∀ x<outputBase k m r B,f.memory x=s.memory x := by
    intro x hx
    exact (congrFun hmF x).trans ((hmQ x (Or.inl hx)).trans (congrFun hmU x))
  refine ⟨10+(tq+1)+5,f,?_,root_halted k f rfl,rfl,hCount,hOutput,hFrontier,hFDenom,?_,?_,?_,?_,?_,by omega⟩
  · rw [execute_add,execute_add,heU,Option.bind_some,heV,Option.bind_some];exact heF
  · intro j hj
    have h:=hValues j hj
    rw [NLAScalarCauchyNumeratorAlgebra.numerator_div_denominator m points a b _ (hAway j hj)] at h
    exact (congrArg (fun memory=>readComplex memory (outputBase k m r B) j) hmF).trans h
  · intro j hj
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory f.memory
      (denominatorValuesBase k m r B) (r) (outputBase k m r B) hLow hDenSpan j hj).trans
        (hSecond.denominator_values j hj)
  · intro x hx
    exact (congrFun hmF x).trans ((hmQ x hx).trans (congrFun hmU x))
  · intro i hi
    exact (prepared_high k 8 9 i returnAssignments v hi (by simp [returnAssignments,destination])).trans
      ((hiQ i (by omega)).trans (prepared_high k 6 7 i quotientAssignments s hi
        (by simp [quotientAssignments,destination])))
  · intro i hi
    exact (congrFun (prepared_registers k 8 9 returnAssignments v) i).trans
      ((hrQ i (by omega)).trans (congrFun (prepared_registers k 6 7 quotientAssignments s) i))

end NLAFFTClientScalarCauchyQueryQuotient
