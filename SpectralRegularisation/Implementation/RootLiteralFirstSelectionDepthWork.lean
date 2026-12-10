module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionScoreBoundsWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionDepthEnvelopeWork

@[expose] public section

/-! The approved linear bound is a consequence of the actual current
reference words and exact squared statistics, not a supplied runtime cap. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation

theorem reference_selector_depth (n : ℕ) (A : CMatrix n) (delta : ℝ)
    (p : NLARootLocalStagePotential.Parameters) (s : MachineState)
    (hn : p.n=n) (hRef : Reference n A delta p s)
    (hNodes : s.indices 114001=s.indices 120004)
    (hr : s.registers 114000=p.radius)
    (ha : ∀ i : Fin n,s.memory (s.indices 114002+2*i.val)=columnSquare n s i)
    (hb : ∀ i : Fin n,s.memory (s.indices 114003+2*i.val)=rowSquare n s i) :
    NLAIndividualReferenceSelector.depth s ≤ 2048*n*p.L+2 := by
  have hOne : (1:ℝ) ≤ (NLARootLocalStagePotential.H p)^6 :=
    one_le_pow₀ (by linarith [hRef.envelope.1])
  have hRatios : ∀ i,i∈List.range (s.indices 0) →
      NLAIndividualReferenceSelector.ratioSq s i ≤ (NLARootLocalStagePotential.H p)^6 := by
    intro i hi
    have hiN : i<n := by
      simpa only [hRef.dimension] using List.mem_range.mp hi
    exact reference_ratio_bound hn hRef hNodes hr ha hb ⟨i,hiN⟩
  have hMax : NLAIndividualReferenceSelector.maxRatio s ≤ (NLARootLocalStagePotential.H p)^6 :=
    fold_max_upper _ _ _ _ hOne hRatios
  have hDepth:=depth_from_H6 p (NLAIndividualReferenceSelector.maxRatio s) hMax
  simpa only [NLAIndividualReferenceSelector.depth,hn] using hDepth

end NLARootLiteralFirstSelection
end
