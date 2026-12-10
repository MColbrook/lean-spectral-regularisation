module

public import SpectralRegularisation.Implementation.RootSeedDualRowsDataWork

@[expose] public section

/-! One actual norm-divided row, including both reused kernel executions.
The positive norm belongs to an ordinary source vector; the combined GS
constructor will derive it from its computed norm window. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedDualRowsRound
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootSeedDualRowsProgram NLARootSeedDualRowsState NLARootSeedDualRowsData
open NLAVectorSquaredSumProgram

structure Result (n source destination j : ℕ) (initial final : MachineState) : Prop
    extends Fixed n source destination final where
  counter : final.indices 94603 = j+1
  words : ∀ i,i < n → readComplex final.memory (destination+2*n*j) i =
    readComplex initial.memory (destination+2*n*j) i /
      ((value n 1 (source+2*n*j) initial.memory:ℝ):ℂ)
  memory : ∀ a,a < destination+2*n*j ∨ destination+2*n*j+2*n ≤ a →
    final.memory a = initial.memory a
  indices : ∀ i,90000 ≤ i → (i < 94600 ∨ 94700 ≤ i) → final.indices i = initial.indices i
  reals : ∀ i,67 ≤ i → final.registers i = initial.registers i

theorem row_correct (n source destination j : ℕ) (initial : MachineState)
    (hpc : initial.pc = address 2) (h : Fixed n source destination initial)
    (hJ : initial.indices 94603 = j)
    (hPositive : 0 < value n 1 (source+2*n*j) initial.memory) :
    ∃ final,execute dualRowsProgram (28*n+29) initial = some final ∧ final.pc = address 1 ∧
      Result n source destination j initial final := by
  let readySum := callResult 2 3 (sumState initial)
  have hSetup := sumSetup_execution {initial with pc:=0} rfl
  have e0 : execute dualRowsProgram 6 initial = some readySum :=
    execute_call 2 3 sumSetup (by decide) rfl initial (sumState initial) hpc 5 hSetup.1 hSetup.2
  have hInput : NLAVectorSquaredSumData.Inputs n (source+2*n*j) 1 {readySum with pc:=0} := by
    have hi := sum_inputs _ _ _ _ initial h hJ
    exact {hi with}
  rcases NLAVectorSquaredSumLoop.squaredSumProgram_correct n (source+2*n*j) 1
      {readySum with pc:=0} rfl hInput with ⟨summed,heSum,hhSum,hpcSum,hSum⟩
  let computed := callResult 3 4 summed
  have e1 : execute dualRowsProgram (7+10*n+1) readySum = some computed :=
    execute_call 3 4 squaredSumProgram (by decide) rfl readySum summed rfl (7+10*n) heSum hhSum
  have hNorm : summed.registers 64 = value n 1 (source+2*n*j) initial.memory := hSum.sum
  have hMemorySum : summed.memory = initial.memory := hSum.memory
  have hFixedSum : Fixed n source destination summed := by
    apply (setup_fixed _ _ _ initial h).transfer
    intro i hi
    exact hSum.indices i (Or.inr (by have hb := fixed_index_large i hi;omega))
  have hFixedComputed : Fixed n source destination computed := hFixedSum.transfer (fun _ _ => rfl)
  have hRowSum : computed.indices 94605 = destination+2*n*j := by
    rw [show computed.indices 94605 = (sumState initial).indices 94605 from
      hSum.indices 94605 (Or.inr (by decide))]
    exact sum_destination _ _ _ _ initial h hJ
  have hCounterSum : computed.indices 94603 = j := by
    rw [show computed.indices 94603 = (sumState initial).indices 94603 from
      hSum.indices 94603 (Or.inr (by decide))]
    simpa [sumState] using hJ
  let readyScale := callResult 4 5 (scaleState computed)
  have hScaleSetup := scaleSetup_execution {computed with pc:=0} rfl
  have e2 : execute dualRowsProgram 5 computed = some readyScale :=
    execute_call 4 5 scaleSetup (by decide) rfl computed (scaleState computed) rfl 4
      hScaleSetup.1 hScaleSetup.2
  have hBase : readyScale.indices 15 = destination+2*n*j := by
    change (scaleState computed).indices 15 = _
    simp [scaleState,hRowSum,hFixedComputed.zero]
  have hCount : readyScale.indices 16 = n := by
    change (scaleState computed).indices 16 = _
    simp [scaleState,hFixedComputed.count,hFixedComputed.zero]
  have hScalar : leadingValue {readyScale with pc:=0} =
      ((value n 1 (source+2*n*j) initial.memory:ℝ):ℂ) := by
    change leadingValue (scaleState computed) = _
    rw [scale_scalar]
    exact congrArg Complex.ofReal hNorm
  have hNonzero : ((value n 1 (source+2*n*j) initial.memory:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast hPositive.ne'
  rcases NLAVectorRawScale.scaleProgram_correct n (destination+2*n*j)
      ((value n 1 (source+2*n*j) initial.memory:ℝ):ℂ) {readyScale with pc:=0}
      rfl hBase hCount hScalar (Or.inr hNonzero) with ⟨scaled,heScale,hhScale,hpcScale,hScale⟩
  let doneScale := callResult 5 6 scaled
  have e3 : execute dualRowsProgram (18*n+7+1) readyScale = some doneScale :=
    execute_call 5 6 NLAComplexPolynomialScale.scaleProgram (by decide) rfl readyScale scaled rfl
      (18*n+7) heScale hhScale
  have hFixedScale : Fixed n source destination scaled := by
    apply (scale_fixed _ _ _ computed hFixedComputed).transfer
    intro i hi
    exact hScale.indices i (by have hb := fixed_index_large i hi;omega)
  have hCounterScale : scaled.indices 94603 = j := by
    rw [hScale.indices 94603 (by decide)]
    simpa [readyScale,callResult,NLAToomDFSController.jumpState,relocateState,scaleState] using hCounterSum
  let final := callResult 6 1 (advanceState scaled)
  have hAdvance := rowAdvance_execution {doneScale with pc:=0} rfl
  have e4 : execute dualRowsProgram 2 doneScale = some final :=
    execute_call 6 1 rowAdvance (by decide) rfl doneScale (advanceState scaled) rfl 1
      hAdvance.1 hAdvance.2
  have e01 := NLAScalarTrialSelector.execute_trans dualRowsProgram 6 (7+10*n+1)
    initial readySum computed e0 e1
  have e02 := NLAScalarTrialSelector.execute_trans dualRowsProgram (6+(7+10*n+1)) 5
    initial computed readyScale e01 e2
  have e03 := NLAScalarTrialSelector.execute_trans dualRowsProgram (6+(7+10*n+1)+5) (18*n+7+1)
    initial readyScale doneScale e02 e3
  have e04 := NLAScalarTrialSelector.execute_trans dualRowsProgram
    (6+(7+10*n+1)+5+(18*n+7+1)) 2 initial doneScale final e03 e4
  have ht : 6+(7+10*n+1)+5+(18*n+7+1)+2 = 28*n+29 := by omega
  rw [ht] at e04
  refine ⟨final,e04,rfl,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply (advance_fixed _ _ _ scaled hFixedScale).transfer
    intro i hi;rfl
  · change (advanceState scaled).indices 94603 = j+1
    simp [advanceState,hCounterScale,hFixedScale.one]
  · intro i hi
    change readComplex scaled.memory (destination+2*n*j) i = _
    have hw := hScale.words i hi
    change readComplex scaled.memory (destination+2*n*j) i =
      readComplex summed.memory (destination+2*n*j) i / _ at hw
    rw [hMemorySum] at hw
    exact hw
  · intro a ha
    change scaled.memory a = initial.memory a
    exact (hScale.memory a ha).trans (congrFun hMemorySum a)
  · intro i hi hout
    change (advanceState scaled).indices i = initial.indices i
    have h0 : i ≠ 94603 := by omega
    have h1 : i ≠ 94604 := by omega
    have h2 : i ≠ 94605 := by omega
    have h3 : i ≠ 59000 := by omega
    have h4 : i ≠ 59001 := by omega
    have h5 : i ≠ 59002 := by omega
    have h6 : i ≠ 15 := by omega
    have h7 : i ≠ 16 := by omega
    simp only [advanceState,Function.update_of_ne h0]
    rw [hScale.indices i (by omega)]
    change (scaleState computed).indices i = initial.indices i
    simp only [scaleState,Function.update_of_ne h7,Function.update_of_ne h6]
    rw [show computed.indices i = (sumState initial).indices i from hSum.indices i (Or.inr (by omega))]
    simp [sumState,h1,h2,h3,h4,h5]
  · intro i hi
    change scaled.registers i = initial.registers i
    rw [hScale.registers i (by omega)]
    change (scaleState computed).registers i = initial.registers i
    have h8 : i ≠ 8 := by omega
    have h9 : i ≠ 9 := by omega
    simp only [scaleState,Function.update_of_ne h9,Function.update_of_ne h8]
    exact hSum.reals i (Or.inr hi)

end NLARootSeedDualRowsRound
end
