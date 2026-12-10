module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationFramesWork

@[expose] public section

/-! The all-column invariant retains already normalized columns/dual rows,
their exact positive factors, the untouched source and every future dual row. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationLoopData
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootSeedColumnNormalizationProgram NLARootSeedColumnNormalizationFixed
  NLARootSeedColumnNormalizationMemory NLARootSeedColumnNormalizationFrames

structure Invariant (n source output dual factors j : ℕ) (initial s : MachineState) : Prop
    extends Fixed n source output dual factors s where
  pc : s.pc=address 1
  counter : s.indices 103003=j
  factor_positive : ∀ k,k < j → 0 < s.memory (factors+2*k)
  factor_imaginary : ∀ k,k < j → s.memory (factors+2*k+1)=0
  right_words : ∀ k,k < j → ∀ i,i < n → readComplex s.memory (output+2*n*k) i=
    readComplex initial.memory (source+2*n*k) i/((s.memory (factors+2*k):ℝ):ℂ)
  dual_words : ∀ k,k < j → ∀ i,i < n → readComplex s.memory (dual+2*n*k) i=
    ((s.memory (factors+2*k):ℝ):ℂ)*readComplex initial.memory (dual+2*n*k) i
  norm_window : ∀ k,k < j →
    (8/9:ℝ) ≤ Real.sqrt (NLAVectorSquaredSumProgram.value n 1 (output+2*n*k) s.memory) ∧
    Real.sqrt (NLAVectorSquaredSumProgram.value n 1 (output+2*n*k) s.memory) ≤ 1
  memory : ∀ a,(a < output ∨ output+2*n*j ≤ a) → (a < dual ∨ dual+2*n*j ≤ a) →
    (a < factors ∨ factors+2*j ≤ a) → s.memory a=initial.memory a
  indices : ∀ i,90000 ≤ i → (i < 103000 ∨ 104000 ≤ i) → s.indices i=initial.indices i
  reals : ∀ i,79 ≤ i → s.registers i=initial.registers i

theorem Invariant.prefix {n source output dual factors j : ℕ} {initial s : MachineState}
    (h : Invariant n source output dual factors j initial s)
    (hOD : output+2*(n*n) ≤ dual) (hDF : dual+2*(n*n) ≤ factors) :
    ∀ a,a < output → s.memory a=initial.memory a := by
  intro a ha
  exact h.memory a (Or.inl ha) (Or.inl (by omega)) (Or.inl (by omega))

theorem Invariant.source_entry {n source output dual factors j : ℕ} {initial s : MachineState}
    (h : Invariant n source output dual factors j initial s)
    (hSource : source+2*(n*n) ≤ output)
    (hOD : output+2*(n*n) ≤ dual) (hDF : dual+2*(n*n) ≤ factors)
    (k i : ℕ) (hk : k < n) (hi : i < n) :
    readComplex s.memory (source+2*n*k) i=readComplex initial.memory (source+2*n*k) i := by
  have hb:=row_word_bound n source k i hk hi
  exact word_eq _ _ _ _ (h.prefix hOD hDF _ (by omega)) (h.prefix hOD hDF _ (by omega))

theorem Invariant.source_value {n source output dual factors j : ℕ} {initial s : MachineState}
    (h : Invariant n source output dual factors j initial s)
    (hSource : source+2*(n*n) ≤ output)
    (hOD : output+2*(n*n) ≤ dual) (hDF : dual+2*(n*n) ≤ factors) (k : ℕ) (hk : k < n) :
    NLAVectorSquaredSumProgram.value n 1 (source+2*n*k) s.memory=
      NLAVectorSquaredSumProgram.value n 1 (source+2*n*k) initial.memory := by
  apply NLAVectorNormalizationAlgebra.value_congr
  intro i hi
  simpa only [one_mul] using h.source_entry hSource hOD hDF k i hk hi

theorem Invariant.unprocessed_dual_word {n source output dual factors j : ℕ} {initial s : MachineState}
    (h : Invariant n source output dual factors j initial s)
    (hOD : output+2*(n*n) ≤ dual) (hDF : dual+2*(n*n) ≤ factors)
    (hj : j < n) (i : ℕ) (hi : i < n) :
    readComplex s.memory (dual+2*n*j) i=readComplex initial.memory (dual+2*n*j) i := by
  have hb:=row_word_bound n dual j i hj hi
  have ho:=row_span n output j hj
  apply word_eq
  · exact h.memory _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
  · exact h.memory _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))

theorem round_invariant (n source output dual factors j : ℕ) (initial s after : MachineState)
    (h : Invariant n source output dual factors j initial s)
    (hR : NLARootSeedColumnNormalizationRound.Result n source output dual factors j
      {s with pc:=address 2} after) (hp : after.pc=address 1) (hj : j < n)
    (hSource : source+2*(n*n) ≤ output)
    (hOD : output+2*(n*n) ≤ dual) (hDF : dual+2*(n*n) ≤ factors) :
    Invariant n source output dual factors (j+1) initial after := by
  refine {
    toFixed:=hR.toFixed
    pc:=hp
    counter:=hR.counter
    factor_positive:=?_
    factor_imaginary:=?_
    right_words:=?_
    dual_words:=?_
    norm_window:=?_
    memory:=?_
    indices:=?_
    reals:=?_}
  · intro k hk
    by_cases he : k=j
    · subst k;exact hR.factor_positive
    · have hkj : k < j := by omega
      rw [(previous_factor n source output dual factors k j _ _ hR hkj hj hOD hDF).1]
      exact h.factor_positive k hkj
  · intro k hk
    by_cases he : k=j
    · subst k;exact hR.factor_imaginary
    · have hkj : k < j := by omega
      rw [(previous_factor n source output dual factors k j _ _ hR hkj hj hOD hDF).2]
      exact h.factor_imaginary k hkj
  · intro k hk i hi
    by_cases he : k=j
    · subst k
      rw [hR.right_words i hi]
      rw [h.source_entry hSource hOD hDF j i hj hi]
    · have hkj : k < j := by omega
      rw [previous_right_word n source output dual factors k j _ _ hR hkj hj hOD hDF i hi,
        (previous_factor n source output dual factors k j _ _ hR hkj hj hOD hDF).1]
      exact h.right_words k hkj i hi
  · intro k hk i hi
    by_cases he : k=j
    · subst k
      rw [hR.dual_words i hi,h.unprocessed_dual_word hOD hDF hj i hi]
    · have hkj : k < j := by omega
      rw [previous_dual_word n source output dual factors k j _ _ hR hkj hj hOD hDF i hi,
        (previous_factor n source output dual factors k j _ _ hR hkj hj hOD hDF).1]
      exact h.dual_words k hkj i hi
  · intro k hk
    by_cases he : k=j
    · subst k;exact hR.norm_window
    · have hkj : k < j := by omega
      rw [previous_value n source output dual factors k j _ _ hR hkj hj hOD hDF]
      exact h.norm_window k hkj
  · intro a hx hy hf
    have hn : 2*n*(j+1)=2*n*j+2*n := by ring
    have hj2 : 2*(j+1)=2*j+2 := by ring
    have hr:=hR.memory a (by omega) (by omega) (by omega)
    have hi:=h.memory a (by omega) (by omega) (by omega)
    exact hr.trans hi
  · intro i hi hout
    exact (hR.indices i hi hout).trans (h.indices i hi hout)
  · intro i hi
    exact (hR.reals i hi).trans (h.reals i hi)

end NLARootSeedColumnNormalizationLoopData
end
