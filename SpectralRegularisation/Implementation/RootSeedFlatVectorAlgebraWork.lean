module

public import SpectralRegularisation.Implementation.RootSeedFlatVectorDataWork

@[expose] public section

/-! The filled source is nonzero from its first actual one word. The
normalized flat vector has the exact real entries and one-column Gram
needed by the old-pole producer, without an assumed norm or Gram oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedFlatVectorAlgebra
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAVectorProjectionEuclidean
open scoped BigOperators

theorem ones_positive (n source : ℕ) (memory : ℕ → ℝ) (hn : 1 ≤ n)
    (hw : ∀ j,j < n → readComplex memory source j=1) :
    0 < NLAVectorSquaredSumProgram.value n 1 source memory := by
  rw [value_norm]
  apply sq_pos_of_ne_zero
  apply norm_ne_zero_iff.mpr
  intro hz
  have he:=congrArg (fun v : EuclideanSpace ℂ (Fin n) => v ⟨0,by omega⟩) hz
  change readComplex memory source (1*0)=0 at he
  have hb : (1:ℂ)=0 := (hw 0 (by omega)).symm.trans (by simpa using he)
  exact one_ne_zero hb

theorem flat_norm_squared (n base : ℕ) (memory : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hw : ∀ j : Fin n,readComplex memory base j=(1:ℂ)/(c:ℂ)) :
    ‖vector n 1 base memory‖^2=(n:ℝ)/c^2 := by
  simp [EuclideanSpace.norm_sq_eq,vector,hw,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hc,nsmul_eq_mul,div_eq_mul_inv]

theorem flat_real_words (n base : ℕ) (memory : ℕ → ℝ) (c : ℝ)
    (hw : ∀ j : Fin n,readComplex memory base j=(1:ℂ)/(c:ℂ)) (j : Fin n) :
    memory (base+2*j)=1/c ∧ memory (base+2*j+1)=0 := by
  have he : readComplex memory base j=((1/c:ℝ):ℂ) := by
    simpa only [Complex.ofReal_div,Complex.ofReal_one] using hw j
  exact ⟨congrArg Complex.re he,congrArg Complex.im he⟩

theorem gram_window (x : ℝ) (hl : (8/9:ℝ) ≤ x) (hu : x ≤ 1) :
    (1/4:ℝ) ≤ x^2 ∧ x^2 ≤ 1 := by constructor <;> nlinarith

end NLARootSeedFlatVectorAlgebra

end
