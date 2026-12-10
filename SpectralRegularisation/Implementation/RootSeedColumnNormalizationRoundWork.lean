module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationCoreWork

@[expose] public section

/-! Physical meaning and complete frames for one actually executed row pair.
The same stored positive scale divides the right column and multiplies its
dual row; the memory proof protects all other columns, rows and factors. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationRound
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootSeedColumnNormalizationProgram NLARootSeedColumnNormalizationState
  NLARootSeedColumnNormalizationFixed NLARootSeedColumnNormalizationMemory
  NLARootSeedColumnNormalizationCore

structure Result (n source output dual factors j : ℕ) (initial final : MachineState) : Prop
    extends Fixed n source output dual factors final where
  counter : final.indices 103003=j+1
  factor_positive : 0 < final.memory (factors+2*j)
  factor_imaginary : final.memory (factors+2*j+1)=0
  right_words : ∀ i,i < n → readComplex final.memory (output+2*n*j) i=
    readComplex initial.memory (source+2*n*j) i/((final.memory (factors+2*j):ℝ):ℂ)
  dual_words : ∀ i,i < n → readComplex final.memory (dual+2*n*j) i=
    ((final.memory (factors+2*j):ℝ):ℂ)*readComplex initial.memory (dual+2*n*j) i
  norm_window : (8/9:ℝ) ≤ Real.sqrt (NLAVectorSquaredSumProgram.value n 1 (output+2*n*j) final.memory) ∧
    Real.sqrt (NLAVectorSquaredSumProgram.value n 1 (output+2*n*j) final.memory) ≤ 1
  memory : ∀ a,(a < output+2*n*j ∨ output+2*n*j+2*n ≤ a) →
    (a < dual+2*n*j ∨ dual+2*n*j+2*n ≤ a) →
    (a < factors+2*j ∨ factors+2*j+2 ≤ a) → final.memory a=initial.memory a
  indices : ∀ i,90000 ≤ i → (i < 103000 ∨ 104000 ≤ i) → final.indices i=initial.indices i
  reals : ∀ i,79 ≤ i → final.registers i=initial.registers i

theorem call_memory (b next : ℕ) (s : MachineState) :
    (callResult b next s).memory=s.memory := by rfl

theorem call_indices (b next : ℕ) (s : MachineState) :
    (callResult b next s).indices=s.indices := by rfl

theorem call_registers (b next : ℕ) (s : MachineState) :
    (callResult b next s).registers=s.registers := by rfl

theorem finished_memory (s : MachineState) : (finished s).memory=(factorState s).memory := by
  simp only [finished,call_memory,advance_state_call,factor_state_call,advanceState]

theorem finished_indices (s : MachineState) :
    (finished s).indices=Function.update s.indices 103003 (s.indices 103003+s.indices 103091) := by
  simp only [finished,call_indices,advance_state_call,factor_state_call,advanceState,factorState]

theorem finished_registers (s : MachineState) :
    (finished s).registers=Function.update s.registers 76 0 := by
  simp only [finished,call_registers,advance_state_call,factor_state_call,advanceState,factorState]

theorem core_meaning (n source output dual factors j : ℕ)
    (initial normalized scaled : MachineState) (hj : j < n)
    (hOutDual : output+2*(n*n) ≤ dual) (hDualFactor : dual+2*(n*n) ≤ factors)
    (h : CoreResult n source output dual factors j initial normalized scaled) :
    Result n source output dual factors j initial (finished scaled) := by
  let final:=finished scaled
  have hFM : final.memory=(factorState scaled).memory:=finished_memory scaled
  have hFI : final.indices=Function.update scaled.indices 103003
      (scaled.indices 103003+scaled.indices 103091):=finished_indices scaled
  have hFR : final.registers=Function.update scaled.registers 76 0:=finished_registers scaled
  have hN:=h.normalized_result
  have hS:=h.scaled_result
  have hNM (a : ℕ) (ha : a<output+2*n*j ∨ output+2*n*j+2*n ≤ a) :
      normalized.memory a=initial.memory a := by
    simpa only [rowState] using hN.memory a ha
  have hSM (a : ℕ) (ha : a<dual+2*n*j ∨ dual+2*n*j+2*n ≤ a) :
      scaled.memory a=normalized.memory a := by
    simpa only [scaleState] using hS.memory a ha
  have hNW (i : ℕ) (hi : i<n) : readComplex normalized.memory (output+2*n*j) i=
      readComplex initial.memory (source+2*n*j) i/((scaleScalar normalized:ℝ):ℂ) := by
    simpa only [rowState,one_mul,scaleScalar] using hN.words i hi
  have hSW (i : ℕ) (hi : i<n) : readComplex scaled.memory (dual+2*n*j) i=
      readComplex normalized.memory (dual+2*n*j) i/((((scaleScalar normalized)⁻¹:ℝ)):ℂ) := by
    simpa only [scaleState] using hS.words i hi
  have hOD : output+2*n*j+2*n ≤ dual+2*n*j := by
    have hb:=row_span n output j hj
    omega
  have hDF : dual+2*n*j+2*n ≤ factors := by
    have hb:=row_span n dual j hj
    omega
  have hFactor : final.memory (factors+2*j)=scaleScalar normalized := by
    rw [hFM]
    exact (factor_real_value scaled _ h.factor_pointer h.imaginary_pointer).trans h.scalar_scaled
  have hImag : final.memory (factors+2*j+1)=0 := by
    rw [hFM]
    exact factor_imaginary_value scaled _ h.imaginary_pointer
  have hNormPrefix : ∀ a,a < dual+2*n*j → final.memory a=normalized.memory a := by
    intro a ha
    rw [hFM]
    have hf:=factor_memory_frame scaled a
      (by rw [h.factor_pointer];omega) (by rw [h.imaginary_pointer];omega)
    exact hf.trans (hSM a (Or.inl ha))
  have hScaledPrefix : ∀ a,a < factors → final.memory a=scaled.memory a := by
    intro a ha
    rw [hFM]
    exact factor_memory_frame scaled a
      (by rw [h.factor_pointer];omega) (by rw [h.imaginary_pointer];omega)
  have hRightFrame (i : ℕ) (hi : i < n) :
      readComplex final.memory (output+2*n*j) i=readComplex normalized.memory (output+2*n*j) i :=
    word_eq _ _ _ _ (hNormPrefix _ (by omega)) (hNormPrefix _ (by omega))
  have hDualFrame (i : ℕ) (hi : i < n) :
      readComplex final.memory (dual+2*n*j) i=readComplex scaled.memory (dual+2*n*j) i :=
    word_eq _ _ _ _ (hScaledPrefix _ (by omega)) (hScaledPrefix _ (by omega))
  have hDualBefore (i : ℕ) (hi : i < n) :
      readComplex normalized.memory (dual+2*n*j) i=readComplex initial.memory (dual+2*n*j) i :=
    word_eq _ _ _ _ (hNM _ (Or.inr (by omega))) (hNM _ (Or.inr (by omega)))
  have hFixed : Fixed n source output dual factors final := by
    apply h.fixed_scaled.transfer
    intro i hi
    have hn : i ≠ 103003 := by unfold FixedIndex at hi;omega
    rw [hFI]
    simp only [Function.update_of_ne hn]
  refine {
    toFixed:=hFixed
    counter:=?_
    factor_positive:=?_
    factor_imaginary:=hImag
    right_words:=?_
    dual_words:=?_
    norm_window:=?_
    memory:=?_
    indices:=?_
    reals:=?_}
  · change final.indices 103003=j+1
    rw [hFI]
    simp [h.counter_scaled,h.fixed_scaled.one]
  · rw [hFactor]
    exact hN.scale_positive
  · intro i hi
    rw [hRightFrame i hi,hFactor]
    exact hNW i hi
  · intro i hi
    rw [hDualFrame i hi,hSW i hi,hDualBefore i hi,hFactor]
    exact reciprocal_division _ _
  · have hv : NLAVectorSquaredSumProgram.value n 1 (output+2*n*j) final.memory=
        NLAVectorSquaredSumProgram.value n 1 (output+2*n*j) normalized.memory :=
      NLAVectorNormalizationAlgebra.value_congr n (output+2*n*j) 1 (output+2*n*j) 1
        final.memory normalized.memory (fun i hi => by simpa only [one_mul] using hRightFrame i hi)
    rw [hv]
    exact hN.norm_window
  · intro a hx hy hf
    change final.memory a=initial.memory a
    rw [hFM]
    have h0 : a ≠ scaled.indices 103010 := by rw [h.factor_pointer];omega
    have h1 : a ≠ scaled.indices 103011 := by rw [h.imaginary_pointer];omega
    exact (factor_memory_frame _ _ h0 h1).trans ((hSM a hy).trans (hNM a hx))
  · intro i hi hout
    have hcounter : i ≠ 103003 := by omega
    have h15 : i ≠ 15 := by omega
    have h16 : i ≠ 16 := by omega
    change final.indices i=initial.indices i
    rw [hFI]
    simp only [Function.update_of_ne hcounter]
    rw [hS.indices i (by omega)]
    change (scaleState normalized).indices i=initial.indices i
    simp only [scaleState,Function.update_of_ne h16,Function.update_of_ne h15]
    rw [hN.indices i (by omega)]
    exact row_index_frame initial i hi hout
  · intro i hi
    have h76 : i ≠ 76 := by omega
    have h77 : i ≠ 77 := by omega
    have h8 : i ≠ 8 := by omega
    have h9 : i ≠ 9 := by omega
    change final.registers i=initial.registers i
    rw [hFR]
    simp only [Function.update_of_ne h76]
    rw [hS.registers i (by omega)]
    change (scaleState normalized).registers i=initial.registers i
    simp only [scaleState,Function.update_of_ne h9,Function.update_of_ne h8,
      Function.update_of_ne h76,Function.update_of_ne h77]
    exact hN.reals i hi

theorem row_correct (n source output dual factors j : ℕ) (initial : MachineState)
    (hp : initial.pc=address 2) (h : Fixed n source output dual factors initial)
    (hJ : initial.indices 103003=j) (hj : j < n)
    (hSource : source+2*(n*n) ≤ output)
    (hOutDual : output+2*(n*n) ≤ dual) (hDualFactor : dual+2*(n*n) ≤ factors)
    (hPositive : 0 < NLAVectorSquaredSumProgram.value n 1 (source+2*n*j) initial.memory) :
    ∃ ticks final,execute rowsProgram ticks initial=some final ∧ final.pc=address 1 ∧
      ticks ≤ 97*n+138 ∧ Result n source output dual factors j initial final := by
  obtain ⟨ticks,normalized,scaled,he,ht,hc⟩:=row_core_correct
    n source output dual factors j initial hp h hJ hj hSource hPositive
  exact ⟨ticks,finished scaled,he,rfl,ht,
    core_meaning n source output dual factors j initial normalized scaled hj hOutDual hDualFactor hc⟩

end NLARootSeedColumnNormalizationRound
end
