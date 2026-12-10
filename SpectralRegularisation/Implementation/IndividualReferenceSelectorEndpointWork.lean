module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorRootWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorGapMathWork

@[expose] public section

/-! Exact approved raw reference-selector endpoint. The quadratic nearest
Euclidean-gap baseline is separate from accelerated nearest-l1 batching. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelector
open DeterministicSpectralRegularisation NLAPolynomialDegree

theorem exists_fixed_reference_selector :
  ∃ (p : Program) (C : ℕ), 0 < C ∧
    ∀ (initial : MachineState),
      initial.pc = 0 → 2 ≤ initial.indices 0 →
      initial.indices 114001 + 2*initial.indices 0 ≤ initial.indices 31 →
      initial.indices 114002 + 2*initial.indices 0 ≤ initial.indices 31 →
      initial.indices 114003 + 2*initial.indices 0 ≤ initial.indices 31 →
      ∃ (ticks : ℕ) (final : MachineState),
        execute p ticks initial = some final ∧ Halted p final ∧
        ticks ≤ C*((initial.indices 0+1)^2 +
          (initial.indices 0+1)*(depth initial+1)) ∧
        final.indices 114010 = initial.indices 31 ∧
        final.indices 114011 = initial.indices 31 + 2*initial.indices 0 ∧
        final.indices 114012 = initial.indices 31 + 4*initial.indices 0 ∧
        final.indices 31 = initial.indices 31 + 5*initial.indices 0 + depth initial ∧
        (∀ i, i < initial.indices 0 →
          readComplex final.memory (final.indices 114010) i =
            (gapSq (initial.indices 0) initial.memory (initial.indices 114001) i : ℂ)) ∧
        (∀ i, i < initial.indices 0 →
          readComplex final.memory (final.indices 114011) i = (score initial i : ℂ)) ∧
        (∀ i, i < initial.indices 0 →
          final.memory (final.indices 114012+i) = (weight initial i : ℝ)) ∧
        final.indices 114013 = badCount initial ∧
        final.indices 114014 = totalWeight initial ∧
        final.indices 114015 < initial.indices 0 ∧
        (∀ i, i < initial.indices 0 →
          weight initial i ≤ weight initial (final.indices 114015)) ∧
        (∀ i, i < final.indices 114015 →
          weight initial i < weight initial (final.indices 114015)) ∧
        final.indices 114016 =
          (if badCount initial ≤ initial.indices 114004 then 0
           else if initial.indices 0 ≤ totalWeight initial then 1 else 2) ∧
        (∀ a, a < initial.indices 31 ∨ final.indices 31 ≤ a →
          final.memory a = initial.memory a) ∧
        (∀ i, i ≠ 31 → (i < 114010 ∨ 114017 ≤ i) →
          (i < 114100 ∨ 115000 ≤ i) → final.indices i = initial.indices i) ∧
        (∀ i, 24 ≤ i → final.registers i = initial.registers i) := by
  refine ⟨NLAIndividualReferenceSelectorProgram.selectorProgram,1000,by decide,?_⟩
  intro initial hp hn hNodes hAlpha hBeta
  obtain ⟨ticks,final,he,hh,ht,hResult⟩:=NLAIndividualReferenceSelectorRoot.program_correct
    initial hp hn ⟨hNodes,hAlpha,hBeta⟩
  have h:=hResult.cache
  have hBest:=NLAIndividualReferenceSelectorBestPrefix.final (by omega : 1 ≤ initial.indices 0) h.best
  refine ⟨ticks,final,he,hh,ht,h.stable.gap_pointer,h.stable.score_pointer,
    h.stable.weight_pointer,h.stable.frontier,?_,?_,?_,h.stable.bad,?_,
    hBest.1,hBest.2.1,hBest.2.2,hResult.decision,?_,?_,h.stable.reals⟩
  · intro i hi
    rw [h.stable.gap_pointer]
    exact h.stable.gap_words i hi
  · intro i hi
    rw [h.stable.score_pointer]
    exact h.stable.score_words i hi
  · intro i hi
    rw [h.stable.weight_pointer]
    exact h.words i hi
  · simpa only [NLAIndividualReferenceSelectorBestPrefix.sumBefore,totalWeight] using h.total
  · intro a ha
    apply h.stable.memory a
    simpa only [h.stable.frontier] using ha
  · intro i h31 hOutput hPrivate
    exact h.stable.metadata i ⟨h31,hOutput,hPrivate⟩

/-- Exact nearest-gap meaning, including repeated nodes and all tie groups. -/
theorem gapSq_attained (n : ℕ) (hn : 2 ≤ n) (memory : ℕ → ℝ)
    (nodes i : ℕ) (hi : i < n) :
    0 ≤ gapSq n memory nodes i ∧
    (∃ j, j < n ∧ j ≠ i ∧ gapSq n memory nodes i = distanceSq memory nodes i j) ∧
    (∀ j, j < n → j ≠ i → gapSq n memory nodes i ≤ distanceSq memory nodes i j) := by
  exact NLAIndividualReferenceSelectorGapMath.gapSq_attained n hn memory nodes i hi

/-- The paper's strict activation and inclusive lower dyadic boundary. -/
theorem active_weight_spec (initial : MachineState) (hn : 2 ≤ initial.indices 0)
    (i : ℕ) (hi : i < initial.indices 0) (ha : active initial i) :
    4 ≤ weight initial i ∧
    (4 : ℝ) ^ weight initial i ≤ ratioSq initial i ∧
    ratioSq initial i < (4 : ℝ) ^ (weight initial i+1) := by
  exact NLAIndividualReferenceSelectorWeightMath.active_weight_spec initial hn i hi ha

end NLAIndividualReferenceSelector
end
