module

public import SpectralRegularisation.Implementation.RootSeedPhysicalGramVectorWork

@[expose] public section

/-! Meaning and frames of an actual immutable-reference projection call.
The supplied Result is the postcondition of the existing physical kernel;
the enclosing loop constructs that execution rather than assuming a trace. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPhysicalGramProjection
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramProgram
  NLARootSeedPhysicalGramState NLARootSeedPhysicalGramParameters
  NLARootSeedPhysicalGramVector NLARootSeedPhysicalGramMath
  NLAVectorProjectionEuclidean NLARootSeedGramSchmidt

theorem projection_initial_pc (n u reference residual : ℕ) (initial final : MachineState) (pc : ℕ)
    (h : NLAVectorProjectionRoot.Result n u reference residual {initial with pc:=pc} final) :
    NLAVectorProjectionRoot.Result n u reference residual initial final := by
  exact {h with}

theorem setup_parameters (n source output reference residual frontier : ℕ) (s : MachineState)
    (h : Parameters n source output reference residual frontier s) :
    Parameters n source output reference residual frontier (projectionSetupState s) := by
  apply h.transfer
  intro i hi
  simp [fixedIndices] at hi
  rcases hi with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi <;>
    subst i <;> simp [projectionSetupState]

theorem setup_inputs (n source output reference residual frontier k : ℕ) (s : MachineState)
    (h : Parameters n source output reference residual frontier s)
    (hk : s.indices 92012 = output+2*n*k) :
    NLAVectorProjectionDotData.Inputs n (output+2*n*k) reference residual (projectionSetupState s) := by
  constructor <;> simp [projectionSetupState,h.count,h.zero,hk,h.referenceWord,h.residualWord]

theorem source_separations (n source output reference residual frontier k : ℕ) (s : MachineState)
    (h : Parameters n source output reference residual frontier s) (hk : k < n) :
    (output+2*n*k+2*n ≤ reference ∨ reference+2*n ≤ output+2*n*k) ∧
      (output+2*n*k+2*n ≤ residual ∨ residual+2*n ≤ output+2*n*k) ∧
      (reference+2*n ≤ residual ∨ residual+2*n ≤ reference) := by
  have hb := NLARootSeedPhysicalGramControl.output_row_before_reference n output k hk
  have hr := h.reference_eq
  have hv := h.residual_eq
  exact ⟨Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩

theorem projection_residual (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j i : Fin n)
    (initial final : MachineState)
    (h : NLAVectorProjectionRoot.Result n (output+2*n*i.val) reference residual initial final)
    (hu : outputColumn n output initial.memory i = scaledGram f c i)
    (hr : vector n 1 reference initial.memory = f j)
    (hv : vector n 1 residual initial.memory =
      partialResidual (scaledGram f c) f j i.val) :
    vector n 1 residual final.memory = partialResidual (scaledGram f c) f j (i.val+1) := by
  have he := projection_vector _ _ _ _ initial final h
  have hu' : vector n 1 (output+2*n*i.val) initial.memory = scaledGram f c i := hu
  rw [hv,NLAVectorProjectionEuclidean.coefficient_inner,hu',hr] at he
  rw [partialResidual_succ _ _ _ i.is_lt]
  exact he

theorem projection_reference (n output reference residual i : ℕ)
    (initial final : MachineState)
    (h : NLAVectorProjectionRoot.Result n (output+2*n*i) reference residual initial final) :
    vector n 1 reference final.memory = vector n 1 reference initial.memory := by
  apply vector_words_eq
  exact h.reference_words

theorem projection_columns (n source output reference residual frontier i : ℕ)
    (initial final : MachineState)
    (hp : Parameters n source output reference residual frontier initial)
    (h : NLAVectorProjectionRoot.Result n (output+2*n*i) reference residual initial final) :
    ∀ j : Fin n, outputColumn n output final.memory j = outputColumn n output initial.memory j := by
  intro j
  apply vector_prefix_frame n (output+2*n*j.val) residual (residual+2*n) _ _
  · have hj := NLARootSeedPhysicalGramControl.output_row_before_reference n output j.val j.is_lt
    have hr := hp.reference_eq
    have hv := hp.residual_eq
    omega
  · exact h.memory

theorem projection_parameters (n source output reference residual frontier i : ℕ)
    (initial final : MachineState)
    (hp : Parameters n source output reference residual frontier initial)
    (h : NLAVectorProjectionRoot.Result n (output+2*n*i) reference residual initial final) :
    Parameters n source output reference residual frontier final := by
  apply hp.transfer
  intro k hk
  apply h.indices
  simp [fixedIndices] at hk
  rcases hk with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk <;> omega

end NLARootSeedPhysicalGramProjection
end
