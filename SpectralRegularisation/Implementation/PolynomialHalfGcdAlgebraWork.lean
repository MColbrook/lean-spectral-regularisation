module

public import SpectralRegularisation.Implementation.PolynomialResultantEuclidWork

@[expose] public section

/-! Polynomial row-transform algebra and a degree-cut reference control.
This is not a fast half-GCD implementation or a RAM cost theorem. -/

noncomputable section

namespace NLAPolynomialHalfGcdAlgebra

open Polynomial

variable {K : Type*} [Field K]

@[ext]
structure Transform (K : Type*) [Field K] where
  a : K[X]
  b : K[X]
  c : K[X]
  d : K[X]

def identity : Transform K := ⟨1,0,0,1⟩
def compose (S T : Transform K) : Transform K :=
  ⟨S.a*T.a+S.b*T.c, S.a*T.b+S.b*T.d,
   S.c*T.a+S.d*T.c, S.c*T.b+S.d*T.d⟩
def act (T : Transform K) (f g : K[X]) : K[X] × K[X] :=
  (T.a*f+T.b*g,T.c*f+T.d*g)
def determinant (T : Transform K) : K[X] := T.a*T.d-T.b*T.c
def step (q : K[X]) : Transform K := ⟨0,1,1,-q⟩

theorem act_identity (f g : K[X]) : act identity f g = (f,g) := by simp [act,identity]
theorem act_compose (S T : Transform K) (f g : K[X]) :
    act (compose S T) f g = act S (act T f g).1 (act T f g).2 := by
  apply Prod.ext <;> simp [act,compose] <;> ring
theorem determinant_identity : determinant (identity : Transform K) = 1 := by
  simp [determinant,identity]
theorem determinant_compose (S T : Transform K) :
    determinant (compose S T) = determinant S*determinant T := by
  simp [determinant,compose]
  ring
theorem determinant_step (q : K[X]) : determinant (step q) = -1 := by simp [determinant,step]

theorem remainder_sub_identity (f g : K[X]) : f%g = f-g*(f/g) := by
  apply eq_sub_of_add_eq
  simpa [mul_comm] using (EuclideanDomain.mod_add_div f g)

theorem act_division_step (f g : K[X]) : act (step (f/g)) f g = (g,f%g) := by
  apply Prod.ext
  · simp [act,step]
  · simp only [act,step,one_mul]
    rw [remainder_sub_identity]
    ring

theorem step_common_divisors (f g q h : K[X]) :
    (h ∣ f ∧ h ∣ g) ↔ (h ∣ (act (step q) f g).1 ∧ h ∣ (act (step q) f g).2) := by
  have hSecond : (act (step q) f g).2 = f-q*g := by
    simp only [act,step,one_mul]
    ring
  have hFirst : (act (step q) f g).1 = g := by simp [act,step]
  rw [hFirst,hSecond]
  constructor
  · rintro ⟨hf,hg⟩
    exact ⟨hg,dvd_sub hf (dvd_mul_of_dvd_right hg q)⟩
  · rintro ⟨hg,hr⟩
    refine ⟨?_,hg⟩
    have ht := dvd_add hr (dvd_mul_of_dvd_right hg q)
    simpa only [sub_add_cancel] using ht

def pairRank (g : K[X]) : ℕ := by
  classical
  exact if g = 0 then 0 else g.natDegree+1

theorem pairRank_mod_lt (f g : K[X]) (hg : g ≠ 0) : pairRank (f%g) < pairRank g := by
  classical
  by_cases hr : f%g = 0
  · simp [pairRank,hr,hg]
  · have hd := degree_mod_lt f hg
    rw [degree_eq_natDegree hr,degree_eq_natDegree hg] at hd
    have hn : (f%g).natDegree < g.natDegree := by exact_mod_cast hd
    simpa [pairRank,hr,hg] using Nat.succ_lt_succ hn

/-- Mathematical degree-cut semantics for the eventual balanced controller.
It uses actual quotient/remainder values, not supplied quotient witnesses. -/
def partialTransform (cut : ℕ) (f g : K[X]) : Transform K := by
  classical
  exact if _h : g = 0 ∨ g.natDegree < cut then identity else
    compose (partialTransform cut g (f%g)) (step (f/g))
termination_by pairRank g
decreasing_by exact pairRank_mod_lt _ _ (by intro hg; apply _h; exact Or.inl hg)

theorem partialTransform_stops (cut : ℕ) (f g : K[X]) :
    (act (partialTransform cut f g) f g).2 = 0 ∨
      (act (partialTransform cut f g) f g).2.natDegree < cut := by
  classical
  rw [partialTransform]
  split_ifs with h
  · simpa only [act_identity] using h
  · rw [act_compose,act_division_step]
    exact partialTransform_stops cut g (f%g)
termination_by pairRank g
decreasing_by exact pairRank_mod_lt _ _ (by intro hg; apply h; exact Or.inl hg)

theorem partialTransform_determinant (cut : ℕ) (f g : K[X]) :
    determinant (partialTransform cut f g) = 1 ∨ determinant (partialTransform cut f g) = -1 := by
  classical
  rw [partialTransform]
  split_ifs with h
  · exact Or.inl determinant_identity
  · rw [determinant_compose,determinant_step]
    rcases partialTransform_determinant cut g (f%g) with hi | hi
    · right; rw [hi]; ring
    · left; rw [hi]; ring
termination_by pairRank g
decreasing_by exact pairRank_mod_lt _ _ (by intro hg; apply h; exact Or.inl hg)

theorem partialTransform_common_divisors (cut : ℕ) (f g h : K[X]) :
    (h ∣ f ∧ h ∣ g) ↔
      (h ∣ (act (partialTransform cut f g) f g).1 ∧
        h ∣ (act (partialTransform cut f g) f g).2) := by
  classical
  rw [partialTransform]
  split_ifs with hs
  · rw [act_identity]
  · rw [act_compose,act_division_step]
    have hStep : (h ∣ f ∧ h ∣ g) ↔ (h ∣ g ∧ h ∣ f%g) := by
      simpa only [act_division_step] using step_common_divisors f g (f/g) h
    exact hStep.trans (partialTransform_common_divisors cut g (f%g) h)
termination_by pairRank g
decreasing_by exact pairRank_mod_lt _ _ (by intro hg; apply hs; exact Or.inl hg)

def partialSteps (cut : ℕ) (f g : K[X]) : ℕ := by
  classical
  exact if _h : g = 0 ∨ g.natDegree < cut then 0 else 1+partialSteps cut g (f%g)
termination_by pairRank g
decreasing_by exact pairRank_mod_lt _ _ (by intro hg; apply _h; exact Or.inl hg)

theorem partialSteps_le_rank (cut : ℕ) (f g : K[X]) : partialSteps cut f g ≤ pairRank g := by
  classical
  rw [partialSteps]
  split_ifs with h
  · omega
  · have hi := partialSteps_le_rank cut g (f%g)
    have hd := pairRank_mod_lt f g (by intro hg; apply h; exact Or.inl hg)
    omega
termination_by pairRank g
decreasing_by exact pairRank_mod_lt _ _ (by intro hg; apply h; exact Or.inl hg)

end NLAPolynomialHalfGcdAlgebra

end
