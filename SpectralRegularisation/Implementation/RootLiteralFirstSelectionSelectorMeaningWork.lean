module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionSemanticsWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionFrameWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionParametersWork

@[expose] public section

/-! Physical output of the actually executed reference selector. This is a
join to the reviewed selector Root.Result, not an assumed successful future
trace: the literal endpoint executes the producer before applying it. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation

theorem selector_actual_meanings {initial final : MachineState}
    (hn : 2 ≤ initial.indices 0)
    (hs : NLAIndividualReferenceSelectorFrontData.SourcesBefore initial)
    (h : NLAIndividualReferenceSelectorWeightRoot.Result initial final) :
    SelectorMeaning initial final := by
  have hStable:=h.cache.stable
  apply selector_meaning_transfer hn hs _ (hStable.reals 114000 (by decide))
    (hStable.reals 114001 (by decide)) (fun a ha=>hStable.memory a (Or.inl ha))
  intro i hi
  apply hStable.metadata i
  simp only [NLAIndividualReferenceSelectorWeightData.PublicIndex]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

theorem selector_actual_reference {n : ℕ} {A : CMatrix n} {delta : ℝ}
    {p : NLARootLocalStagePotential.Parameters} {initial final : MachineState}
    (hRef : Reference n A delta p initial)
    (h : NLAIndividualReferenceSelectorWeightRoot.Result initial final) :
    Reference n A delta p final := by
  apply hRef.transfer _ _ (fun a ha=>h.cache.stable.memory a (Or.inl ha))
  · intro i hi
    apply h.cache.stable.metadata i
    simp only [NLAIndividualReferenceSelectorWeightData.PublicIndex]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  · rw [h.cache.stable.frontier]
    omega

theorem selector_actual_scalar {n : ℕ} {delta : ℝ} {initial final : MachineState}
    (hs : ScalarFields n delta initial)
    (h : NLAIndividualReferenceSelectorWeightRoot.Result initial final) : ScalarFields n delta final := by
  apply hs.transfer _ (h.cache.stable.reals 90000 (by decide))
  intro i hi
  apply h.cache.stable.metadata i
  simp only [NLAIndividualReferenceSelectorWeightData.PublicIndex]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

theorem selector_actual_parameters {n : ℕ} {delta : ℝ} {p : NLARootLocalStagePotential.Parameters}
    {initial final : MachineState} (hp : ParameterWords n delta initial p)
    (h : NLAIndividualReferenceSelectorWeightRoot.Result initial final) : ParameterWords n delta final p :=
  hp.transfer (h.cache.stable.metadata 91010 ⟨by decide,Or.inl (by decide),Or.inl (by decide)⟩)
    (h.cache.stable.reals 106180 (by decide))

end NLARootLiteralFirstSelection
end
