module

/- Attributed actual arbitrary-query cofactor consumer port of ScalarCauchyQuerySecondWork;
original source SHA256 15d11a28a3d4165be2bef30da5810297842e0f38653fb3a63444c89bdd0ecd9f.
Actual polynomial calls use the verified fixed32 FFT backend. The internal compile-time
radix threshold is 32; every runtime dimension, independent rank, zero dimension, repeated
query, source span, Away premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyQueryFirstWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyQuerySecond
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAFFTClientScalarCauchyQueryProgram NLAFFTClientScalarCauchyQueryData NLAFFTClientScalarCauchyQueryMetadata

structure Output (k m r pointsBase leftBase rightBase queryBase B ticks : ℕ) (points a b z : ℕ→ℂ)
    (initial final : MachineState) : Prop where
  execution : execute (rootProgram k) ticks initial=some final
  pc : final.pc=address k 6
  geometry : Geometry k m r pointsBase leftBase rightBase queryBase B final
  savedNumerator : final.indices 42317=numeratorValuesBase k m r B
  leaves : final.indices 2605=2^Nat.clog 2 (r)
  front : final.indices 2616=NLAFFTClientMultipointAllocationResult.compactFront k (r) (firstEnd k m r B)
  output : final.indices 2636=denominatorValuesBase k m r B
  numerator_values : ∀ j<r,readComplex final.memory (numeratorValuesBase k m r B) j=
    (NLAScalarCauchyNumeratorAlgebra.numerator m points a b).eval (z j)
  denominator_values : ∀ j<r,readComplex final.memory (denominatorValuesBase k m r B) j=
    (NLAPolynomialInterpolationAlgebra.pointProduct m points).eval (z j)
  memory : ∀ x : ℕ,x<firstEnd k m r B ∨ outputBase k m r B≤x → final.memory x=initial.memory x
  indices : ∀ i : ℕ,42400 ≤ i → final.indices i=initial.indices i
  registers : ∀ i : ℕ,32 ≤ i → final.registers i=initial.registers i
  clock : ticks≤NLAFFTClientPolynomialMultipointExecution.multipointClock k (capacity m) (r)+12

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

theorem second_correct (k m r pointsBase leftBase rightBase queryBase B t0 : ℕ) (hk : 32≤k)
    (points a b z : ℕ→ℂ) (initial s : MachineState)
    (hFirst : NLAFFTClientScalarCauchyQueryFirst.Output k m r pointsBase leftBase rightBase queryBase B t0 points a b z initial s) :
    ∃ ticks v,Output k m r pointsBase leftBase rightBase queryBase B ticks points a b z s v := by
  let u:=prepared k 4 5 denominatorAssignments s
  have heU : execute (rootProgram k) 11 s=some u :=
    setup_execution k 4 5 denominatorAssignments (by decide) rfl s hFirst.pc
  have hmU : u.memory=s.memory:=prepared_memory k 4 5 denominatorAssignments s
  obtain ⟨hGRaw,hSave,hArena,hN,hM,hP,hS,hB⟩:=denominator_values k m r pointsBase leftBase rightBase queryBase B s
    hFirst.geometry hFirst.leaves hFirst.front hFirst.output
  have hGU : Geometry k m r pointsBase leftBase rightBase queryBase B u :=
    geometry_transfer k m r pointsBase leftBase rightBase queryBase B (run denominatorAssignments s) u hGRaw (fun _ _=>rfl)
  have hBeforeFirst : firstArena k m B≤firstEnd k m r B :=arenaEnd_ge k (capacity m) (r) (firstArena k m B)
  have hBeforeP : denominatorSource k m B+2*capacity m≤firstEnd k m r B :=
    (root_table_ends k m B).1.trans hBeforeFirst
  have hBeforeNodes : queryBase+2*r≤firstEnd k m r B:=hFirst.queryBefore.trans hBeforeFirst
  obtain ⟨tm,raw,heM,hhM,hpcM,htM,hLeaves,hFront,hOut,hOutStart,hOutEnd,hFrontEnd,hValues,hmM,hiM,hrM⟩:=
    NLAFFTClientMultipointAllocationResult.multipointProgram_allocated k (capacity m) (r)
      (denominatorSource k m B) (queryBase) (firstEnd k m r B) hk
      (NLAPolynomialInterpolationAlgebra.pointProduct m points)
      z (denominator_degree m points)
      hBeforeP hBeforeNodes {u with pc:=0} rfl hN hM hP hS hB
      (by simpa only [hmU] using hFirst.denominator_words) (by simpa only [hmU] using hFirst.node_words)
  let f:=callResult k 5 6 raw
  have heF : execute (rootProgram k) (tm+1) u=some f :=
    execute_call k 5 6 (NLAFFTClientPolynomialMultipointProgram.rootProgram k) (by decide) rfl u raw rfl tm heM hhM
  have hLow : ∀ x<firstEnd k m r B,f.memory x=s.memory x := by
    intro x hx
    exact (hmM x (Or.inl hx)).trans (congrFun hmU x)
  have hNumSpan : numeratorValuesBase k m r B+2*r≤firstEnd k m r B := by
    have h:=values_span k (capacity m) (r) (firstArena k m B)
    exact h
  refine ⟨11+(tm+1),f,?_,rfl,?_,?_,hLeaves,hFront,hOut,?_,?_,?_,?_,?_,by omega⟩
  · rw [execute_add,heU,Option.bind_some];exact heF
  · exact geometry_high_transfer k m r pointsBase leftBase rightBase queryBase B u f hGU (fun i hi=>hiM i (by omega))
  · exact (hiM 42317 (by decide)).trans hSave
  · intro j hj
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory f.memory
      (numeratorValuesBase k m r B) (r) (firstEnd k m r B) hLow hNumSpan j hj).trans
        (hFirst.numerator_values j hj)
  · simpa only [hOut,denominatorValuesBase,f,callResult,NLAToomDFSController.jumpState,relocateState] using hValues
  · intro x hx
    exact (hmM x hx).trans (congrFun hmU x)
  · intro i hi
    exact (hiM i (by omega)).trans (prepared_high k 4 5 i denominatorAssignments s hi
      (by simp [denominatorAssignments,destination]))
  · intro i hi
    exact (hrM i hi).trans (congrFun (prepared_registers k 4 5 denominatorAssignments s) i)

end NLAFFTClientScalarCauchyQuerySecond
