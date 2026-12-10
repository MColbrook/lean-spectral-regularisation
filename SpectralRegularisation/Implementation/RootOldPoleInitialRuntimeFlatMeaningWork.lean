module

public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeWordsWork

@[expose] public section

/-! The actual normalized flat words survive all later buffers. The prior
flat real-word and norm-square proofs are attributed reuse, not re-proved
normalization or supplied vector/norm assumptions. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialRuntimeFlatMeaning
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAVectorProjectionEuclidean
  NLARootOldPoleInitialRuntimePipeline NLARootOldPoleInitialRuntimeFrames
  NLARootOldPoleInitialRuntimeWords

structure Certificate (initial current : MachineState) : Prop where
  scale_positive : 0 < current.registers 106150
  words : ∀ j : Fin (initial.indices 0),readComplex current.memory (current.indices 91092) j=
    (1:ℂ)/(current.registers 106150:ℂ)
  real_words : ∀ j : Fin (initial.indices 0),current.memory (current.indices 91092+2*j)=1/current.registers 106150
  imaginary_words : ∀ j : Fin (initial.indices 0),current.memory (current.indices 91092+2*j+1)=0
  norm_window : (8/9:ℝ) ≤ ‖NLARootSeedFlatVector.q initial current‖ ∧ ‖NLARootSeedFlatVector.q initial current‖ ≤ 1
  gram_formula : NLARootSeedFlatVector.gamma initial current=(initial.indices 0:ℝ)/(current.registers 106150)^2
  gram_window : (1/4:ℝ) ≤ NLARootSeedFlatVector.gamma initial current ∧ NLARootSeedFlatVector.gamma initial current ≤ 1

variable {q R : ℕ} {initial saved scalar flat core direction outer updated : MachineState}

theorem flat_pointer (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    updated.indices 91092=flat.indices 91092 := by
  have hc:core.indices 91092=flat.indices 91092:=by
    rw [h.core_eq]
    exact NLARootOldPoleCoreScalar.computed_index_frame {flat with pc:=0} 91092
      (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (post_core_index h 91092 (by decide) (by left;decide) (by decide) (by decide) (by decide)
    (by left;decide) (by left;decide)).trans hc

theorem flat_span (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    flat.indices 91092+2*initial.indices 0 ≤ flat.indices 31 := by
  rw [h.flat_result.q_pointer,h.flat_result.frontier,h.flat_result.end_pointer]
  change scalar.indices 31+2*scalar.indices 0+2*initial.indices 0 ≤ scalar.indices 31+4*scalar.indices 0
  rw [h.scalar_dimension]
  omega

theorem flat_certificate (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    Certificate initial updated := by
  have hc:0 < updated.registers 106150:=by rw [scale_constant h];exact h.flat_result.scale_positive
  have hWords:∀ j : Fin (initial.indices 0),readComplex updated.memory (updated.indices 91092) j=
      (1:ℂ)/(updated.registers 106150:ℂ):=by
    have hw:=h.flat_result.words
    dsimp only at hw
    rw [h.scalar_dimension] at hw
    intro j
    rw [flat_pointer h,scale_constant h]
    exact (NLARootSeedPrefixTargetData.word_prefix (initial.indices 0) (flat.indices 91092) (flat.indices 31)
      flat.memory updated.memory (flat_span h) (post_flat_prefix h) j.val j.is_lt).trans (hw j)
  have hNorm:(8/9:ℝ) ≤ ‖NLARootSeedFlatVector.q initial updated‖ ∧
      ‖NLARootSeedFlatVector.q initial updated‖ ≤ 1:=by
    have hv:NLARootSeedFlatVector.q initial updated=
        vector (initial.indices 0) 1 (flat.indices 91092) flat.memory:=by
      unfold NLARootSeedFlatVector.q
      rw [flat_pointer h]
      exact euclidean_prefix _ _ _ flat.memory updated.memory (flat_span h) (post_flat_prefix h)
    rw [hv]
    have hw:=h.flat_result.norm_window
    dsimp only [NLARootSeedFlatVector.q] at hw
    rw [h.scalar_dimension] at hw
    exact hw
  refine ⟨hc,hWords,?_,?_,hNorm,?_,?_⟩
  · intro j
    exact (NLARootSeedFlatVectorAlgebra.flat_real_words _ _ _ _ hWords j).1
  · intro j
    exact (NLARootSeedFlatVectorAlgebra.flat_real_words _ _ _ _ hWords j).2
  · exact NLARootSeedFlatVectorAlgebra.flat_norm_squared _ _ _ _ hc hWords
  · exact NLARootSeedFlatVectorAlgebra.gram_window _ hNorm.1 hNorm.2

theorem Certificate.transfer {initial current final : MachineState} (h : Certificate initial current)
    (hp : final.indices 91092=current.indices 91092) (hm : final.memory=current.memory)
    (hc : final.registers 106150=current.registers 106150) : Certificate initial final := by
  have hq:NLARootSeedFlatVector.q initial final=NLARootSeedFlatVector.q initial current:=by
    unfold NLARootSeedFlatVector.q
    rw [hp,hm]
  refine ⟨by rw [hc];exact h.scale_positive,?_,?_,?_,?_,?_,?_⟩
  · intro j;rw [hp,hm,hc];exact h.words j
  · intro j;rw [hp,hm,hc];exact h.real_words j
  · intro j;rw [hp,hm];exact h.imaginary_words j
  · rw [hq];exact h.norm_window
  · change ‖NLARootSeedFlatVector.q initial final‖^2=_
    rw [hq,hc];exact h.gram_formula
  · change (1/4:ℝ) ≤ ‖NLARootSeedFlatVector.q initial final‖^2 ∧ ‖NLARootSeedFlatVector.q initial final‖^2 ≤ 1
    rw [hq];exact h.gram_window

end NLARootOldPoleInitialRuntimeFlatMeaning
end
