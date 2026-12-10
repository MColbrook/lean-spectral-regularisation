module

/- Attributed higher-client port of ScalarCauchyEvaluationSecondWork; original guarded
source SHA256 171d634a2b58647514f9bac28fce249223ebbb75bf3ef1ae9277cdd7fe4f0753. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyEvaluationFirstWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyEvaluationSecond
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAFFTClientScalarCauchyEvaluationProgram NLAFFTClientScalarCauchyEvaluationData NLAFFTClientScalarCauchyEvaluationMetadata

structure Output (k m pointsBase leftBase rightBase B ticks : ℕ) (points a b : ℕ→ℂ)
    (initial final : MachineState) : Prop where
  execution : execute (rootProgram k) ticks initial=some final
  pc : final.pc=address k 8
  geometry : Geometry k m pointsBase leftBase rightBase B final
  savedNumerator : final.indices 42317=numeratorValuesBase k m B
  leaves : final.indices 2605=2^Nat.clog 2 (samples m)
  front : final.indices 2616=NLAFFTClientMultipointAllocationResult.compactFront k (samples m) (firstEnd k m B)
  output : final.indices 2636=denominatorValuesBase k m B
  numerator_values : ∀ j<samples m,readComplex final.memory (numeratorValuesBase k m B) j=
    (NLAScalarCauchyNumeratorAlgebra.numerator m points a b).eval (NLAScalarCauchyExternalNodes.point (samples m) j)
  denominator_values : ∀ j<samples m,readComplex final.memory (denominatorValuesBase k m B) j=
    (NLAPolynomialInterpolationAlgebra.pointProduct m points).eval (NLAScalarCauchyExternalNodes.point (samples m) j)
  memory : ∀ x : ℕ,x<firstEnd k m B ∨ outputBase k m B≤x → final.memory x=initial.memory x
  indices : ∀ i : ℕ,42400 ≤ i → final.indices i=initial.indices i
  registers : ∀ i : ℕ,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientPolynomialMultipointExecution.multipointClock k (capacity m) (samples m)+12

theorem arenaEnd_ge (k N m B : ℕ) : B≤NLAFFTClientMultipointAllocationResult.arenaEnd k N m B := by
  unfold NLAFFTClientMultipointAllocationResult.arenaEnd NLAFFTClientPolynomialMultipointLayout.workspaceEnd
    NLAFFTClientMultipointAllocationResult.compactFront NLAFFTClientPolynomialMultipointLayout.workspace
    NLAFFTClientPolynomialMultipointLayout.remainderBase NLAFFTClientPolynomialMultipointLayout.treeEnd
    NLAPolynomialProductTreeLayout.levelBase
  omega

theorem values_span (k N m B : ℕ) :
    NLAFFTClientMultipointAllocationResult.outputBase k m B+2*m≤NLAFFTClientMultipointAllocationResult.arenaEnd k N m B := by
  have hCapacity:=Nat.le_pow_clog (by decide : 1<2) m
  have h : NLAFFTClientMultipointAllocationResult.outputBase k m B+2*m≤
      NLAFFTClientMultipointAllocationResult.compactFront k m B := by
    unfold NLAFFTClientMultipointAllocationResult.outputBase NLAFFTClientMultipointAllocationResult.compactFront
      NLAFFTClientPolynomialMultipointLayout.workspace
    rw [NLAFFTClientPolynomialMultipointLayout.remainderBase_succ]
    omega
  unfold NLAFFTClientMultipointAllocationResult.arenaEnd NLAFFTClientPolynomialMultipointLayout.workspaceEnd
  omega

theorem second_correct (k m pointsBase leftBase rightBase B t0 : ℕ) (hk : 32 ≤ k)
    (points a b : ℕ→ℂ) (initial s : MachineState)
    (hFirst : NLAFFTClientScalarCauchyEvaluationFirst.Output k m pointsBase leftBase rightBase B t0 points a b initial s) :
    ∃ ticks v,Output k m pointsBase leftBase rightBase B ticks points a b s v := by
  let u:=prepared k 6 7 denominatorAssignments s
  have heU : execute (rootProgram k) 11 s=some u :=
    setup_execution k 6 7 denominatorAssignments (by decide) rfl s hFirst.pc
  have hmU : u.memory=s.memory:=prepared_memory k 6 7 denominatorAssignments s
  obtain ⟨hGRaw,hSave,hArena,hN,hM,hP,hS,hB⟩:=denominator_values k m pointsBase leftBase rightBase B s
    hFirst.geometry hFirst.leaves hFirst.front hFirst.output
  have hGU : Geometry k m pointsBase leftBase rightBase B u :=
    geometry_transfer k m pointsBase leftBase rightBase B (run denominatorAssignments s) u hGRaw (fun _ _=>rfl)
  have hBeforeFirst : firstArena k m B≤firstEnd k m B :=arenaEnd_ge k (capacity m) (samples m) (firstArena k m B)
  have hBeforeP : denominatorSource k m B+2*capacity m≤firstEnd k m B := by
    have h:=(root_table_ends k m B).1
    change denominatorSource k m B+2*capacity m≤nodeBase k m B at h
    unfold firstArena at hBeforeFirst;omega
  have hBeforeNodes : nodeBase k m B+2*samples m≤firstEnd k m B:=hBeforeFirst
  obtain ⟨tm,raw,heM,hhM,hpcM,htM,hLeaves,hFront,hOut,hOutStart,hOutEnd,hFrontEnd,hValues,hmM,hiM,hrM⟩:=
    NLAFFTClientMultipointAllocationResult.multipointProgram_allocated k (capacity m) (samples m)
      (denominatorSource k m B) (nodeBase k m B) (firstEnd k m B) hk
      (NLAPolynomialInterpolationAlgebra.pointProduct m points)
      (NLAScalarCauchyExternalNodes.point (samples m)) (denominator_degree m points)
      hBeforeP hBeforeNodes {u with pc:=0} rfl hN hM hP hS hB
      (by simpa only [hmU] using hFirst.denominator_words) (by simpa only [hmU] using hFirst.node_words)
  let f:=callResult k 7 8 raw
  have heF : execute (rootProgram k) (tm+1) u=some f :=
    execute_call k 7 8 (NLAFFTClientPolynomialMultipointProgram.rootProgram k) (by decide) rfl u raw rfl tm heM hhM
  have hLow : ∀ x<firstEnd k m B,f.memory x=s.memory x := by
    intro x hx
    exact (hmM x (Or.inl hx)).trans (congrFun hmU x)
  have hNumSpan : numeratorValuesBase k m B+2*samples m≤firstEnd k m B := by
    have h:=values_span k (capacity m) (samples m) (firstArena k m B)
    exact h
  refine ⟨11+(tm+1),f,?_,rfl,?_,?_,hLeaves,hFront,hOut,?_,?_,?_,?_,?_,by omega⟩
  · rw [execute_add,heU,Option.bind_some];exact heF
  · exact geometry_high_transfer k m pointsBase leftBase rightBase B u f hGU (fun i hi=>hiM i (by omega))
  · exact (hiM 42317 (by decide)).trans hSave
  · intro j hj
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory f.memory
      (numeratorValuesBase k m B) (samples m) (firstEnd k m B) hLow hNumSpan j hj).trans
        (hFirst.numerator_values j hj)
  · simpa only [hOut,denominatorValuesBase,f,callResult,NLAToomDFSController.jumpState,relocateState] using hValues
  · intro x hx
    exact (hmM x hx).trans (congrFun hmU x)
  · intro i hi
    exact (hiM i (by omega)).trans (prepared_high k 6 7 i denominatorAssignments s hi
      (by simp [denominatorAssignments,destination]))
  · intro i hi
    exact (hrM i hi).trans (congrFun (prepared_registers k 6 7 denominatorAssignments s) i)

end NLAFFTClientScalarCauchyEvaluationSecond
