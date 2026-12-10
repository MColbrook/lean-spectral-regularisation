module

public import SpectralRegularisation.Implementation.RootSeedPhysicalGramProjectionWork

@[expose] public section

/-! Actual positive normalization of the completed GS residual.
The normalization parameter is computed by Tight15. LI, rather than an
assumed numerical lower bound, discharges the positive residual premise. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPhysicalGramNormalize
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramProgram
  NLARootSeedPhysicalGramState NLARootSeedPhysicalGramParameters
  NLARootSeedPhysicalGramVector NLARootSeedPhysicalGramMath
  NLAVectorProjectionEuclidean NLARootSeedGramSchmidt

def computedScale (s : MachineState) : ℝ := s.registers 70*s.registers 78

structure Result (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n)
    (initial final : MachineState) : Prop
    extends Parameters n source output reference residual frontier final where
  column : final.indices 92010 = j.val
  scale_positive : 0 < computedScale final
  normalized_column : outputColumn n output final.memory j =
    scaledGram f (updatedScale c j (computedScale final)) j
  previous_columns : ∀ i : Fin n,i.val < j.val →
    outputColumn n output final.memory i = outputColumn n output initial.memory i
  squared_window : (127/128:ℝ) ≤ ‖outputColumn n output final.memory j‖^2 ∧
    ‖outputColumn n output final.memory j‖^2 ≤ 1
  memory : ∀ a,a < output+2*n*j.val ∨ output+2*n*j.val+2*n ≤ a →
    final.memory a = initial.memory a
  indices : ∀ i,90000 ≤ i → final.indices i = initial.indices i
  reals : ∀ i,200 ≤ i → final.registers i = initial.registers i

theorem setup_parameters (n source output reference residual frontier : ℕ) (s : MachineState)
    (h : Parameters n source output reference residual frontier s) :
    Parameters n source output reference residual frontier (normalizationSetupState s) := by
  apply h.transfer
  intro i hi
  simp [fixedIndices] at hi
  rcases hi with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi <;>
    subst i <;> simp [normalizationSetupState]

theorem normalize_column (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n)
    (hf : LinearIndependent ℂ f) (hc : ∀ i,c i ≠ 0)
    (initial : MachineState) (hpc : initial.pc = address 10)
    (h : Parameters n source output reference residual frontier initial)
    (hJ : initial.indices 92010 = j.val)
    (hv : vector n 1 residual initial.memory = partialResidual (scaledGram f c) f j j.val) :
    ∃ ticks final,execute gramProgram ticks initial = some final ∧ final.pc = address 12 ∧
      ticks ≤ 115*n+233 ∧ Result n source output reference residual frontier f c j initial final := by
  let ready := callResult 10 11 (normalizationSetupState initial)
  have hSetup := normalizationSetup_execution {initial with pc:=0} rfl
  have hs : execute gramProgram 6 initial = some ready :=
    execute_call 10 11 normalizationSetup (by decide) rfl initial
      (normalizationSetupState initial) hpc 5 hSetup.1 hSetup.2
  have hCount : ready.indices 59000 = n := by
    simp [ready,callResult,NLAToomDFSController.jumpState,relocateState,
      normalizationSetupState,h.count,h.zero]
  have hSource : ready.indices 59001 = residual := by
    simp [ready,callResult,NLAToomDFSController.jumpState,relocateState,
      normalizationSetupState,h.residualWord,h.zero]
  have hStride : ready.indices 59002 = 1 := by
    simp [ready,callResult,NLAToomDFSController.jumpState,relocateState,normalizationSetupState]
  have hDest : ready.indices 59600 = output+2*n*j.val := by
    simp [ready,callResult,NLAToomDFSController.jumpState,relocateState,
      normalizationSetupState,h.outputWord,hJ,h.stride,Nat.mul_comm,Nat.mul_left_comm]
  have hSeparate : output+2*n*j.val+2*n ≤ residual ∨ residual+2*n ≤ output+2*n*j.val := by
    have hj := NLARootSeedPhysicalGramControl.output_row_before_reference n output j.val j.is_lt
    have hr := h.reference_eq
    have hv := h.residual_eq
    exact Or.inl (by omega)
  have hPositive : 0 < NLAVectorSquaredSumProgram.value n 1 residual ready.memory := by
    change 0 < NLAVectorSquaredSumProgram.value n 1 residual initial.memory
    rw [NLAVectorProjectionEuclidean.value_norm,hv]
    exact completed_residual_positive f c hf hc j
  rcases NLAVectorTightNormalizationRoot.normalizationProgram_correct n residual 1
      (output+2*n*j.val) {ready with pc:=0} rfl hCount hSource hStride hDest
      (by decide) hSeparate hPositive with ⟨ticks,normalized,he,hh,hpcn,hClock,hResult⟩
  let final := callResult 11 12 normalized
  have hn : execute gramProgram (ticks+1) ready = some final :=
    execute_call 11 12 NLAVectorTightNormalizationProgram.normalizationProgram (by decide) rfl
      ready normalized rfl ticks he hh
  have hall := NLAScalarTrialSelector.execute_trans gramProgram 6 (ticks+1) initial ready final hs hn
  refine ⟨6+(ticks+1),final,hall,rfl,?_,?_⟩
  · change 6+(ticks+1) ≤ 115*n+233
    change ticks ≤ 115*n+226 at hClock
    omega
  · have hp : Parameters n source output reference residual frontier normalized := by
      apply (setup_parameters _ _ _ _ _ _ initial h).transfer
      intro i hi
      have hb : 85003 ≤ i := by
        simp [fixedIndices] at hi
        rcases hi with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi <;> omega
      exact hResult.indices i hb
    refine ⟨hp.call_transfer 11 12,?_,hResult.scale_positive,?_,?_,?_,?_,?_,?_⟩
    · change normalized.indices 92010 = j.val
      rw [hResult.indices 92010 (by decide)]
      simpa [ready,callResult,NLAToomDFSController.jumpState,relocateState,normalizationSetupState] using hJ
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
      simp [ready,callResult,NLAToomDFSController.jumpState,relocateState,
        normalizationSetupState,h0,h1,h2,h3]
    · intro i hi
      change normalized.registers i = initial.registers i
      exact hResult.reals i (by omega)

end NLARootSeedPhysicalGramNormalize
end
