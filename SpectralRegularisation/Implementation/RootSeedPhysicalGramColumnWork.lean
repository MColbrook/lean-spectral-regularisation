module

public import SpectralRegularisation.Implementation.RootSeedPhysicalGramInnerLoopWork
public import SpectralRegularisation.Implementation.RootSeedPhysicalGramNormalizeWork

@[expose] public section

/-! A complete actual physical GS column: gather the original matrix
column twice, project against previous computed columns, then normalize
the derived nonzero residual. No trace, scalar or residual is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPhysicalGramColumn
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramProgram
  NLARootSeedPhysicalGramState NLARootSeedPhysicalGramParameters
  NLARootSeedPhysicalGramVector NLARootSeedPhysicalGramMath
  NLAVectorProjectionEuclidean NLARootSeedGramSchmidt

structure Result (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n)
    (initial final : MachineState) : Prop
    extends Parameters n source output reference residual frontier final where
  column : final.indices 92010 = j.val
  scale_positive : 0 < NLARootSeedPhysicalGramNormalize.computedScale final
  normalized_column : outputColumn n output final.memory j =
    scaledGram f (updatedScale c j (NLARootSeedPhysicalGramNormalize.computedScale final)) j
  previous_columns : ∀ i : Fin n,i.val < j.val →
    outputColumn n output final.memory i = scaledGram f c i
  squared_window : (127/128:ℝ) ≤ ‖outputColumn n output final.memory j‖^2 ∧
    ‖outputColumn n output final.memory j‖^2 ≤ 1
  memory : ∀ a,a < output ∨ frontier ≤ a → final.memory a = initial.memory a
  indices : ∀ i,90000 ≤ i → i ≠ 92011 → i ≠ 92012 → (i < 92020 ∨ 92024 ≤ i) →
    final.indices i = initial.indices i
  reals : ∀ i,200 ≤ i → final.registers i = initial.registers i

theorem column_correct (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n)
    (hf : LinearIndependent ℂ f) (hc : ∀ i,c i ≠ 0)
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
  rcases NLARootSeedPhysicalGramNormalize.normalize_column _ _ _ _ _ _ f c j hf hc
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
