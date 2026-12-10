module


public import SpectralRegularisation.Implementation.RootAssemblyCoordinateTrialWork

@[expose] public section

noncomputable section
set_option autoImplicit false

/- The proofs below adapt normalize_column from RootSeedPhysicalGramNormalizeWork and
column_correct from RootSeedPhysicalGramColumnWork, retaining their instruction traces and frames.
The input condition uses the tested current prefix span, including when the unused tail is empty. -/

namespace NLARootSeedPhysicalGramNormalize
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramProgram
  NLARootSeedPhysicalGramState NLARootSeedPhysicalGramParameters
  NLARootSeedPhysicalGramVector NLARootSeedPhysicalGramMath
  NLAVectorProjectionEuclidean NLARootSeedGramSchmidt

theorem normalize_outside_prefix (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n)
    (hf : f j ∉ Submodule.span ℂ (f '' Set.Iio j)) (hc : ∀ i,c i ≠ 0)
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
    exact sq_pos_of_pos (norm_pos_iff.mpr (fun hz => hf ((NLARootAssemblyCoordinateTrial.residual_zero_iff f c hc j).mp hz)))
  rcases NLAVectorTightNormalizationRoot.normalizationProgram_correct n residual 1
      (output+2*n*j.val) {ready with pc:=0} rfl hCount hSource hStride hDest
      (by decide) hSeparate hPositive with ⟨ticks,normalized,he,hh,hpcn,hClock,hResult⟩
  let final := callResult 11 12 normalized
  have hn : execute gramProgram (ticks+1) ready = some final :=
    execute_call 11 12 NLAVectorTightNormalizationProgram.normalizationProgram (by decide) rfl
      ready normalized rfl ticks he hh
  have hall := NLAScalarTrialSelector.execute_trans gramProgram 6 (ticks+1) initial ready final hs hn
  refine ⟨6+(ticks+1),final,hall,rfl,?_,?_⟩
  · change ticks ≤ 115*n+226 at hClock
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

namespace NLARootSeedPhysicalGramColumn
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramProgram
  NLARootSeedPhysicalGramState NLARootSeedPhysicalGramParameters
  NLARootSeedPhysicalGramVector NLARootSeedPhysicalGramMath
  NLAVectorProjectionEuclidean NLARootSeedGramSchmidt

theorem column_outside_prefix (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n)
    (hf : f j ∉ Submodule.span ℂ (f '' Set.Iio j)) (hc : ∀ i,c i ≠ 0)
    (initial : MachineState) (hpc : initial.pc = address 2)
    (h : Parameters n source output reference residual frontier initial)
    (hJ : initial.indices 92010 = j.val)
    (hF : ∀ i : Fin n,matrixColumn n source initial.memory i = f i)
    (hu : ∀ i : Fin n,i.val < j.val → outputColumn n output initial.memory i = scaledGram f c i) :
    ∃ ticks final,execute gramProgram ticks initial = some final ∧ final.pc = address 12 ∧
      ticks ≤ (44*n+28)*j.val+131*n+244 ∧
      Result n source output reference residual frontier f c j initial final := by
  rcases NLARootSeedPhysicalGramGatherLoop.column_gather_correct n source output reference residual frontier
      j.val initial hpc h hJ j.is_lt with ⟨gathered,hg,hpcg,hG⟩
  have hJg : gathered.indices 92010 = j.val := (hG.indices _ (Or.inl (by decide))).trans hJ
  have hRef := (gathered_reference_vector _ _ _ _ _ _ j initial gathered hG).trans (hF j)
  have hRes := (gathered_residual_vector _ _ _ _ _ _ j initial gathered hG).trans (hF j)
  have hUg : ∀ i : Fin n,i.val < j.val → outputColumn n output gathered.memory i = scaledGram f c i := by
    intro i hi
    have he := output_column_prefix_eq n output reference gathered.memory initial.memory
      (by rw [h.reference_eq]) (fun a ha => hG.memory a (Or.inl ha)) i
    exact he.trans (hu i hi)
  rcases NLARootSeedPhysicalGramInnerLoop.initialized_inner_loop _ _ _ _ _ _ f c j
      gathered hpcg hG.toParameters hJg hRef hRes hUg with ⟨ti,projected,hi,hpci,hClockI,hI⟩
  rcases NLARootSeedPhysicalGramNormalize.normalize_outside_prefix _ _ _ _ _ _ f c j hf hc
      projected hpci hI.toParameters hI.column hI.residual_vector with ⟨tn,final,hn,hpcn,hClockN,hN⟩
  have hgi := NLAScalarTrialSelector.execute_trans gramProgram (16*n+7) ti initial gathered projected hg hi
  have hall := NLAScalarTrialSelector.execute_trans gramProgram ((16*n+7)+ti) tn initial projected final hgi hn
  refine ⟨(16*n+7)+ti+tn,final,hall,hpcn,by omega,?_⟩
  refine ⟨hN.toParameters,hN.column,hN.scale_positive,hN.normalized_column,?_,hN.squared_window,?_,?_,?_⟩
  · intro i hi
    exact (hN.previous_columns i hi).trans (hI.columns i hi)
  · intro a ha
    have hr := h.reference_eq
    have hv := h.residual_eq
    have hf' := h.frontier_eq
    have hj := NLARootSeedPhysicalGramControl.output_row_before_reference n output j.val j.is_lt
    have hna : a < output+2*n*j.val ∨ output+2*n*j.val+2*n ≤ a := by omega
    have hia : a < residual ∨ frontier ≤ a := by omega
    have hga : a < reference ∨ frontier ≤ a := by omega
    exact (hN.memory a hna).trans ((hI.memory a hia).trans (hG.memory a hga))
  · intro i hi hi' hi'' hout
    exact (hN.indices i hi).trans ((hI.indices i hi hi' hi'').trans (hG.indices i hout))
  · intro i hi
    exact (hN.reals i hi).trans ((hI.reals i hi).trans (hG.reals i hi))

end NLARootSeedPhysicalGramColumn

end
