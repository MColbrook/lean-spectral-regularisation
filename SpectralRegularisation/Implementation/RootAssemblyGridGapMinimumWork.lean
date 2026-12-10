module


public import SpectralRegularisation.Implementation.RootAssemblyGridGapWitnessWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridRadius

def distanceScore (a b : ℂ) := (a.re-b.re)*(a.re-b.re)+(a.im-b.im)*(a.im-b.im)
theorem score_eq (a b : ℂ) : distanceScore a b=Complex.normSq (a-b):=by
  simp [distanceScore,Complex.normSq_apply]

theorem score_pos {a b : ℂ} (h : a≠b) : 0<distanceScore a b := by
  rw [score_eq];exact Complex.normSq_pos.mpr (sub_ne_zero.mpr h)

structure Best (a : ℂ) (old : ℕ→ℂ) (k : ℕ) (score taxicab : ℝ) : Prop where
  bound : score≤64
  min : ∀ j, j < k → distanceScore a (old j)≠0 → score≤distanceScore a (old j)
  witness : score=64 ∨ ∃ j, j < k ∧ distanceScore a (old j)≠0 ∧
    score=distanceScore a (old j) ∧ taxicab=l1 (a-old j)

theorem best_init (a : ℂ) (old : ℕ→ℂ) : Best a old 0 64 0 :=
  ⟨le_rfl,by omega,Or.inl rfl⟩

theorem best_succ {a : ℂ} {old : ℕ→ℂ} {k : ℕ} {score taxicab : ℝ} (h : Best a old k score taxicab) :
    let dist:=distanceScore a (old k)
    let useNew:=dist≠0 ∧ dist<score
    Best a old (k+1) (if useNew then dist else score) (if useNew then l1 (a-old k) else taxicab) := by
  intro d takeIt
  by_cases take : takeIt
  · simp only [if_pos take]
    have update : d≠0 ∧ d<score:=take
    refine ⟨update.2.le.trans h.bound,?_,Or.inr ⟨k,by omega,update.1,rfl,rfl⟩⟩
    intro j hj ne
    by_cases eq : j=k
    · simpa only [eq] using le_rfl (a:=d)
    · exact update.2.le.trans (h.min j (by omega) ne)
  · simp only [if_neg take]
    refine ⟨h.bound,?_,?_⟩
    · intro j hj ne
      by_cases eq : j=k
      · subst j
        exact le_of_not_gt fun lt=>take ⟨ne,lt⟩
      · exact h.min j (by omega) ne
    · rcases h.witness with eq | ⟨j,hj,hz,eq,ev⟩
      · exact Or.inl eq
      · exact Or.inr ⟨j,by omega,hz,eq,ev⟩

theorem best_final {a : ℂ} {old : ℕ→ℂ} {n : ℕ} {score taxicab : ℝ}
    (h : Best a old n score taxicab) (ex : ∃ j, j < n ∧ old j≠a ∧ distanceScore a (old j)<64) :
    ∃ j, j < n ∧ old j≠a ∧ score=Complex.normSq (a-old j) ∧ taxicab=l1 (a-old j) ∧
      ∀ k, k < n → old k≠a → ‖a-old j‖≤‖a-old k‖ := by
  obtain ⟨k,hk,hz,small⟩:=ex
  have H:=h.min k hk (ne_of_gt (score_pos hz.symm))
  rcases h.witness with eq | ⟨j,hj,jn,js,jt⟩
  · linarith
  · have ne : old j≠a:=by
      intro eq;apply jn;simp [score_eq,eq]
    refine ⟨j,hj,ne,js.trans (score_eq _ _),jt,?_⟩
    intro i hi off
    have le:=h.min i hi (ne_of_gt (score_pos off.symm))
    rw [js,score_eq,score_eq,←Complex.sq_norm,←Complex.sq_norm] at le
    nlinarith only [le,norm_nonneg (a-old j),norm_nonneg (a-old i)]

end NLARootAssemblyGridRadius
end
