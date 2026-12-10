module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationMemoryWork

@[expose] public section

/-! Actual execution of one separate column normalization and inverse dual-row
scaling, including all ordinary setters, guarded division and factor stores.
Kernel result records below are constructed by the two actual executions. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationCore
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootSeedColumnNormalizationProgram NLARootSeedColumnNormalizationState
  NLARootSeedColumnNormalizationFixed NLARootSeedColumnNormalizationMemory

def finished (scaled : MachineState) : MachineState :=
  callResult 7 1 (advanceState (callResult 6 7 (factorState (callResult 5 6 scaled))))

structure CoreResult (n source output dual factors j : ℕ)
    (initial normalized scaled : MachineState) : Prop where
  normalized_result : NLAVectorNormalizationRoot.Result n (source+2*n*j) 1 (output+2*n*j)
    {rowState initial with pc:=0} normalized
  scaled_result : NLAVectorRawScale.Result n (dual+2*n*j)
    ((((scaleScalar normalized)⁻¹:ℝ)):ℂ) {scaleState normalized with pc:=0} scaled
  fixed_scaled : Fixed n source output dual factors scaled
  counter_scaled : scaled.indices 103003=j
  factor_pointer : scaled.indices 103010=factors+2*j
  imaginary_pointer : scaled.indices 103011=factors+2*j+1
  scalar_scaled : scaled.registers 77=scaleScalar normalized

theorem call_reset (b next : ℕ) (s : MachineState) :
    {callResult b next s with pc:=0}={s with pc:=0} := by rfl

theorem scale_state_call (b next : ℕ) (s : MachineState) :
    scaleState (callResult b next s)=scaleState s := by rfl

theorem factor_state_call (b next : ℕ) (s : MachineState) :
    factorState (callResult b next s)=factorState s := by rfl

theorem advance_state_call (b next : ℕ) (s : MachineState) :
    advanceState (callResult b next s)=advanceState s := by rfl

/-- Keep relocation addresses abstract when using the scalar setter. This
avoids unfolding the long imported normalization code merely to forget pc. -/
theorem scale_setup_after_call (b next : ℕ) (s : MachineState) (hs : 0<scaleScalar s) :
    execute scaleSetup 6 {callResult b next s with pc:=0}=some (scaleState (callResult b next s)) ∧
      Halted scaleSetup (scaleState (callResult b next s)) := by
  rw [call_reset,scale_state_call]
  simpa only [scaleState,scaleScalar] using
    scaleSetup_execution {s with pc:=0} rfl hs.ne'

theorem scalar_after_call (b next : ℕ) (s : MachineState) :
    leadingValue (scaleState (callResult b next s))=((((scaleScalar s)⁻¹:ℝ)):ℂ) := by
  rw [scale_state_call]
  exact scale_scalar s

theorem factor_store_after_call (b next : ℕ) (s : MachineState) :
    execute factorStore 3 {callResult b next s with pc:=0}=some (factorState (callResult b next s)) ∧
      Halted factorStore (factorState (callResult b next s)) := by
  rw [call_reset,factor_state_call]
  simpa only [factorState] using factorStore_execution {s with pc:=0} rfl

theorem advance_after_call (b next : ℕ) (s : MachineState) :
    execute rowAdvance 1 {callResult b next s with pc:=0}=some (advanceState (callResult b next s)) ∧
      Halted rowAdvance (advanceState (callResult b next s)) := by
  rw [call_reset,advance_state_call]
  simpa only [advanceState] using rowAdvance_execution {s with pc:=0} rfl

theorem row_core_correct (n source output dual factors j : ℕ) (initial : MachineState)
    (hp : initial.pc=address 2) (h : Fixed n source output dual factors initial)
    (hJ : initial.indices 103003=j) (hj : j < n)
    (hSource : source+2*(n*n) ≤ output)
    (hPositive : 0 < NLAVectorSquaredSumProgram.value n 1 (source+2*n*j) initial.memory) :
    ∃ ticks normalized scaled,execute rowsProgram ticks initial=some (finished scaled) ∧
      ticks ≤ 97*n+138 ∧ CoreResult n source output dual factors j initial normalized scaled := by
  rcases row_values n source output dual factors j initial h hJ with
    ⟨hCount,hSrc,hStride,hOut,hDual,hFactor,hImag⟩
  let ready:=callResult 2 3 (rowState initial)
  have hs:=rowSetup_execution {initial with pc:=0} rfl
  have e0 : execute rowsProgram 10 initial=some ready :=
    execute_call 2 3 rowSetup (by decide) rfl initial (rowState initial) hp 9 hs.1 hs.2
  have hSeparate : output+2*n*j+2*n ≤ source+2*n*j ∨
      source+2*n*j+2*1*n ≤ output+2*n*j := by
    right
    have hb:=row_span n source j hj
    omega
  have hReady : {ready with pc:=0}={rowState initial with pc:=0} := call_reset 2 3 (rowState initial)
  obtain ⟨tN,normalized,eN,hhN,_,hcN,hN⟩:=NLAVectorNormalizationRoot.normalizationProgram_correct
    n (source+2*n*j) 1 (output+2*n*j) {rowState initial with pc:=0} rfl
    hCount hSrc hStride hOut (by decide) hSeparate hPositive
  let computed:=callResult 3 4 normalized
  have e1 : execute rowsProgram (tN+1) ready=some computed :=
    execute_call 3 4 NLAVectorNormalizationProgram.normalizationProgram (by decide) rfl
      ready normalized rfl tN (by rw [hReady];exact eN) hhN
  have hFixedN : Fixed n source output dual factors normalized := by
    apply (row_fixed n source output dual factors initial h).transfer
    intro i hi
    exact hN.indices i (by have hb:=fixed_index_bounds i hi;omega)
  have hFixedC : Fixed n source output dual factors computed:=hFixedN.transfer (fun _ _ => rfl)
  have hDualN : normalized.indices 103008=dual+2*n*j :=
    (hN.indices 103008 (by decide)).trans hDual
  have hFactorN : normalized.indices 103010=factors+2*j :=
    (hN.indices 103010 (by decide)).trans hFactor
  have hImagN : normalized.indices 103011=factors+2*j+1 :=
    (hN.indices 103011 (by decide)).trans hImag
  have hCounterN : normalized.indices 103003=j := by
    rw [hN.indices 103003 (by decide)]
    simpa [rowState] using hJ
  let prepared:=callResult 4 5 (scaleState computed)
  have hsS:=scale_setup_after_call 3 4 normalized hN.scale_positive
  have e2 : execute rowsProgram 7 computed=some prepared :=
    execute_call 4 5 scaleSetup (by decide) rfl computed (scaleState computed) rfl 6 hsS.1 hsS.2
  have hPrepared : {prepared with pc:=0}={scaleState normalized with pc:=0} := by
    change {callResult 4 5 (scaleState computed) with pc:=0}={scaleState normalized with pc:=0}
    rw [call_reset,show scaleState computed=scaleState normalized from scale_state_call 3 4 normalized]
  have hBase : (scaleState normalized).indices 15=dual+2*n*j := by
    simpa [scaleState,hFixedN.zero] using hDualN
  have hNum : (scaleState normalized).indices 16=n := by
    simp [scaleState,hFixedN.count,hFixedN.zero]
  have hScalar : leadingValue {scaleState normalized with pc:=0}=((((scaleScalar normalized)⁻¹:ℝ)):ℂ) :=
    scale_scalar normalized
  have hInverse : ((((scaleScalar normalized)⁻¹:ℝ)):ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero hN.scale_positive.ne'
  obtain ⟨scaled,eS,hhS,_,hS⟩:=NLAVectorRawScale.scaleProgram_correct n (dual+2*n*j)
    ((((scaleScalar normalized)⁻¹:ℝ)):ℂ) {scaleState normalized with pc:=0} rfl hBase hNum hScalar (Or.inr hInverse)
  let afterScale:=callResult 5 6 scaled
  have e3 : execute rowsProgram (18*n+7+1) prepared=some afterScale :=
    execute_call 5 6 NLAComplexPolynomialScale.scaleProgram (by decide) rfl
      prepared scaled rfl (18*n+7) (by rw [hPrepared];exact eS) hhS
  let stored:=callResult 6 7 (factorState afterScale)
  have hsF:=factor_store_after_call 5 6 scaled
  have e4 : execute rowsProgram 4 afterScale=some stored :=
    execute_call 6 7 factorStore (by decide) rfl afterScale (factorState afterScale) rfl 3 hsF.1 hsF.2
  have hsA:=advance_after_call 6 7 (factorState afterScale)
  have e5 : execute rowsProgram 2 stored=some (finished scaled) :=
    execute_call 7 1 rowAdvance (by decide) rfl stored (advanceState stored) rfl 1 hsA.1 hsA.2
  have e01:=NLAScalarTrialSelector.execute_trans rowsProgram 10 (tN+1) initial ready computed e0 e1
  have e02:=NLAScalarTrialSelector.execute_trans rowsProgram (10+(tN+1)) 7 initial computed prepared e01 e2
  have e03:=NLAScalarTrialSelector.execute_trans rowsProgram (10+(tN+1)+7) (18*n+7+1)
    initial prepared afterScale e02 e3
  have e04:=NLAScalarTrialSelector.execute_trans rowsProgram (10+(tN+1)+7+(18*n+7+1)) 4
    initial afterScale stored e03 e4
  have e05:=NLAScalarTrialSelector.execute_trans rowsProgram (10+(tN+1)+7+(18*n+7+1)+4) 2
    initial stored (finished scaled) e04 e5
  refine ⟨10+(tN+1)+7+(18*n+7+1)+4+2,normalized,scaled,e05,?_,?_⟩
  · change tN ≤ 79*n+106 at hcN
    omega
  · refine {
      normalized_result:=hN
      scaled_result:=hS
      fixed_scaled:=?_
      counter_scaled:=?_
      factor_pointer:=?_
      imaginary_pointer:=?_
      scalar_scaled:=?_}
    · apply (scale_fixed n source output dual factors normalized hFixedN).transfer
      intro i hi
      exact hS.indices i (by have hb:=fixed_index_bounds i hi;omega)
    · rw [hS.indices 103003 (by decide)]
      change (scaleState normalized).indices 103003=j
      simpa [scaleState] using hCounterN
    · rw [hS.indices 103010 (by decide)]
      change (scaleState normalized).indices 103010=factors+2*j
      simpa [scaleState] using hFactorN
    · rw [hS.indices 103011 (by decide)]
      change (scaleState normalized).indices 103011=factors+2*j+1
      simpa [scaleState] using hImagN
    · rw [hS.registers 77 (by decide)]
      change (scaleState normalized).registers 77=scaleScalar normalized
      simp [scaleState]

end NLARootSeedColumnNormalizationCore
end
