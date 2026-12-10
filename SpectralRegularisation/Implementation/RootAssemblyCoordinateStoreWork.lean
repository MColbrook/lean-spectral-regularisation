module


public import SpectralRegularisation.Implementation.RootAssemblyCoordinateDecisionWork
public import SpectralRegularisation.Implementation.RootAssemblyCoordinateAcceptWork

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace NLARootAssemblyCoordinateStore
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramProgram
  NLARootSeedPhysicalGramState NLARootSeedPhysicalGramParameters
  NLARootSeedPhysicalGramVector NLARootSeedPhysicalGramMath
  NLAVectorProjectionEuclidean NLARootSeedGramSchmidt NLARootSeedPhysicalGramNormalize
  NLABalancedRecoveryStageSequence
open scoped Classical

def storeProgram : Program := sequenceProgram normalizationSetup NLAVectorTightNormalizationProgram.normalizationProgram

/-- Send the computed residual to the tight normalization routine, which returns the actual
scale and writes only the new output column. The numerical argument follows
`NLARootSeedPhysicalGramNormalize.normalize_column`. -/
theorem normalize_current (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n)
    (hf : f j ∉ Submodule.span ℂ (f '' Set.Iio j)) (hc : ∀ i,c i ≠ 0)
    (initial : MachineState) (hpc : initial.pc = 0)
    (h : Parameters n source output reference residual frontier initial)
    (hJ : initial.indices 92010 = j.val)
    (hv : vector n 1 residual initial.memory = partialResidual (scaledGram f c) f j j.val) :
    ∃ ticks final,execute storeProgram ticks initial = some final ∧ Halted storeProgram final ∧
      ticks ≤ 115*n+232 ∧ Result n source output reference residual frontier f c j initial final := by
  let ready := normalizationSetupState initial
  have hSetup := normalizationSetup_execution initial hpc
  have hCount : ready.indices 59000 = n := by
    simp [ready,
      normalizationSetupState,h.count,h.zero]
  have hSource : ready.indices 59001 = residual := by
    simp [ready,
      normalizationSetupState,h.residualWord,h.zero]
  have hStride : ready.indices 59002 = 1 := by
    simp [ready,normalizationSetupState]
  have hDest : ready.indices 59600 = output+2*n*j.val := by
    simp [ready,
      normalizationSetupState,h.outputWord,hJ,h.stride,Nat.mul_comm,Nat.mul_left_comm]
  have hSeparate : output+2*n*j.val+2*n ≤ residual ∨ residual+2*n ≤ output+2*n*j.val := by
    have hj := NLARootSeedPhysicalGramControl.output_row_before_reference n output j.val j.is_lt
    have hr := h.reference_eq
    have hv := h.residual_eq
    exact Or.inl (by omega)
  have hPositive : 0 < NLAVectorSquaredSumProgram.value n 1 residual ready.memory := by
    change 0 < NLAVectorSquaredSumProgram.value n 1 residual initial.memory
    rw [NLAVectorProjectionEuclidean.value_norm,hv]
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun hz => hf ((NLARootAssemblyCoordinateTrial.residual_zero_iff f c hc j).mp hz)))
  rcases NLAVectorTightNormalizationRoot.normalizationProgram_correct n residual 1
      (output+2*n*j.val) {ready with pc:=0} rfl hCount hSource hStride hDest
      (by decide) hSeparate hPositive with ⟨ticks,normalized,he,hh,hpcn,hClock,hResult⟩
  let final := relocateState normalizationSetup.length normalized
  have hall := execute_sequence normalizationSetup NLAVectorTightNormalizationProgram.normalizationProgram initial ready normalized 5 ticks hSetup.1 hSetup.2 he
  refine ⟨_,final,hall,halted_sequence _ _ _ hh,?_,?_⟩
  · change ticks ≤ 115*n+226 at hClock
    omega
  · have hp : Parameters n source output reference residual frontier normalized := by
      apply (setup_parameters _ _ _ _ _ _ initial h).transfer
      intro i hi
      have hb : 85003 ≤ i := by
        simp [fixedIndices] at hi
        rcases hi with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi <;> omega
      exact hResult.indices i hb
    refine ⟨hp.pc_transfer _,?_,hResult.scale_positive,?_,?_,?_,?_,?_,?_⟩
    · change normalized.indices 92010 = j.val
      rw [hResult.indices 92010 (by decide)]
      simpa [ready,normalizationSetupState] using hJ
    · have hWords := NLAVectorProjectionEuclidean.rescaling_vector n 1 residual
        (output+2*n*j.val) {ready with pc:=0} normalized
        ((normalized.registers 70*normalized.registers 78:ℝ):ℂ) hResult.words
      change vector n 1 (output+2*n*j.val) normalized.memory = _
      change vector n 1 (output+2*n*j.val) normalized.memory =
        ((normalized.registers 70*normalized.registers 78:ℝ):ℂ)⁻¹ •
          vector n 1 residual initial.memory at hWords
      rw [hWords,hv]
      exact normalized_completed_residual f c hc j (computedScale final)
    · intro i hi
      change vector n 1 (output+2*n*i.val) normalized.memory =
        vector n 1 (output+2*n*i.val) initial.memory
      apply vector_prefix_frame n (output+2*n*i.val) (output+2*n*j.val)
        (output+2*n*j.val+2*n) _ _
      · have hm : (2*n)*(i.val+1) ≤ (2*n)*j.val := Nat.mul_le_mul_left (2*n) (by omega)
        nlinarith
      · exact hResult.memory
    · change (127/128:ℝ) ≤ ‖vector n 1 (output+2*n*j.val) normalized.memory‖^2 ∧
        ‖vector n 1 (output+2*n*j.val) normalized.memory‖^2 ≤ 1
      simpa only [NLAVectorProjectionEuclidean.value_norm] using hResult.squared_window
    · exact hResult.memory
    · intro i hi
      change normalized.indices i = initial.indices i
      rw [hResult.indices i (by omega)]
      have h0 : i ≠ 59000 := by omega
      have h1 : i ≠ 59001 := by omega
      have h2 : i ≠ 59002 := by omega
      have h3 : i ≠ 59600 := by omega
      simp [ready,
        normalizationSetupState,h0,h1,h2,h3]
    · intro i hi
      change normalized.registers i = initial.registers i
      exact hResult.reals i (by omega)


end NLARootAssemblyCoordinateStore
end
