module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentConjugateStepWork

@[expose] public section

/-! Finite prefix for actual linear-space conjugation. The original
source words are preserved by the proved lower source/output ordering. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentConjugateData
open DeterministicSpectralRegularisation NLAPolynomialDegree

def conjugateProgram : Program := NLALocalIterationMixedMomentLoopCode.code
  116070 116060 116091 NLALocalIterationMixedMomentConjugateStep.stepProgram

structure Cache (count source output : ℕ) (t : MachineState) : Prop where
  count : t.indices 116060=count
  source : t.indices 116061=source
  output : t.indices 116062=output
  zero : t.indices 116090=0
  one : t.indices 116091=1
  two : t.indices 116092=2

structure Prefix (source output e : ℕ) (initial t : MachineState) : Prop where
  words : ∀ k : ℕ,k<e → readComplex t.memory output k=star (readComplex initial.memory source k)
  memory : ∀ a : ℕ,a < output ∨ output+2*e ≤ a → t.memory a=initial.memory a
  indices : ∀ i,47200 ≤ i → (i<116070 ∨ 116074 ≤ i) → t.indices i=initial.indices i
  registers : ∀ i,83 ≤ i → t.registers i=initial.registers i

structure Result (count source output : ℕ) (initial final : MachineState) : Prop where
  words : ∀ k : ℕ,k<count → readComplex final.memory output k=star (readComplex initial.memory source k)
  memory : ∀ a : ℕ,a < output ∨ output+2*count ≤ a → final.memory a=initial.memory a
  indices : ∀ i,47200 ≤ i → (i<116070 ∨ 116074 ≤ i) → final.indices i=initial.indices i
  registers : ∀ i,83 ≤ i → final.registers i=initial.registers i

theorem cache_step {count source output j : ℕ} {initial final : MachineState}
    (hc : Cache count source output initial)
    (h : NLALocalIterationMixedMomentConjugateStep.Result source output j initial final) :
    Cache count source output final :=
  ⟨(h.indices _ (by decide) (by decide)).trans hc.count,
    (h.indices _ (by decide) (by decide)).trans hc.source,
    (h.indices _ (by decide) (by decide)).trans hc.output,
    (h.indices _ (by decide) (by decide)).trans hc.zero,
    (h.indices _ (by decide) (by decide)).trans hc.one,
    (h.indices _ (by decide) (by decide)).trans hc.two⟩

theorem cache_bump {count source output : ℕ} {t : MachineState} (h : Cache count source output t) :
    Cache count source output (countedLoopBump t 116070 116091 0) := by
  constructor <;> simp [countedLoopBump,h.count,h.source,h.output,h.zero,h.one,h.two]

theorem prefix_zero (source output : ℕ) (initial : MachineState) : Prefix source output 0 initial initial := by
  refine ⟨?_,fun _ _=>rfl,fun _ _ _=>rfl,fun _ _=>rfl⟩
  intro k hk
  omega

theorem source_word {source output e count : ℕ} {initial t : MachineState}
    (h : Prefix source output e initial t) (hs : source+2*count ≤ output)
    (k : ℕ) (hk : k<count) : readComplex t.memory source k=readComplex initial.memory source k := by
  apply Complex.ext
  · exact h.memory _ (Or.inl (by omega))
  · exact h.memory _ (Or.inl (by omega))

theorem prefix_step {count source output j : ℕ} {initial before after : MachineState}
    (hp : Prefix source output j initial before) (hj : j<count) (hs : source+2*count ≤ output)
    (hr : NLALocalIterationMixedMomentConjugateStep.Result source output j before after) :
    Prefix source output (j+1) initial after := by
  refine ⟨?_,?_,?_,?_⟩
  · intro k hk
    by_cases hkj : k=j
    · subst k
      exact hr.word.trans (congrArg star (source_word hp hs j hj))
    · apply Eq.trans _ (hp.words k (by omega))
      apply Complex.ext
      · exact hr.memory _ (Or.inl (by omega))
      · exact hr.memory _ (Or.inl (by omega))
  · intro a ha
    exact (hr.memory a (by omega)).trans (hp.memory a (by omega))
  · intro i hi ho
    exact (hr.indices i hi (by omega)).trans (hp.indices i hi ho)
  · intro i hi
    exact (hr.registers i hi).trans (hp.registers i hi)

theorem prefix_bump {source output e : ℕ} {initial t : MachineState}
    (h : Prefix source output e initial t) :
    Prefix source output e initial (countedLoopBump t 116070 116091 0) := by
  refine ⟨h.words,h.memory,?_,h.registers⟩
  intro i hi ho
  have hNot : i≠116070:=by omega
  simpa only [countedLoopBump,Function.update_of_ne hNot] using h.indices i hi ho

end NLALocalIterationMixedMomentConjugateData
end
