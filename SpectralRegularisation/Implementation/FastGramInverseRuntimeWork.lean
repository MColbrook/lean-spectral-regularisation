module

public import SpectralRegularisation.Implementation.UniformMatrixRootWork

@[expose] public section

noncomputable section
namespace NLAFastGramInverseRuntime
open NLAUniformMatrixRoot

/-- Analysis clock for the two-child inverse dispatcher. Six
actual square-multiplication root calls occur at an internal node. The extra
natural coefficient bounds its ordinary array/control work. The actual
inverse-program trace is bounded by this recurrence in
PositiveInverseRecursiveWork. -/
def inverseClock (q R extra : ℕ) : ℕ → ℕ
  | 0 => 23
  | depth+1 => 2*inverseClock q R extra depth+6*(rootClock q R (2^depth)+1)+
      extra*((2^(depth+1))*(2^(depth+1)))+extra

/-- The checked matrix clock has exponent strictly above2 as well as below
the target p. This is derived from q²≤R and the actual strict rank gap. -/
theorem exists_matrix_clock_exponent (q R : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ) < (q:ℝ)^p) :
    ∃ ω, 2 < ω ∧ ω < p ∧ ∃ C > 0, ∀ n,
      (rootClock q R n : ℝ) ≤ C*((max 1 n : ℕ):ℝ)^ω := by
  obtain ⟨ω,hPositive,hω,hNewGap⟩ := exists_positive_rank_exponent q R p hq hRank hGap
  have hSquare : (q:ℝ)^(2:ℝ) ≤ R := by
    have h : (q:ℝ)*(q:ℝ) ≤ R := by exact_mod_cast hRank
    simpa only [Real.rpow_two,pow_two] using h
  have hTwo : 2 < ω := (Real.rpow_lt_rpow_left_iff (by exact_mod_cast (show 1 < q by omega))).mp
    (hSquare.trans_lt hNewGap)
  obtain ⟨C,hC,hClock⟩ := rootClock_exponent_bound q R ω hq hRank hNewGap
  exact ⟨ω,hTwo,hω,C,hC,hClock⟩

theorem inverseClock_real_bound (q R extra : ℕ) (ω C : ℝ) (hω : 2 < ω) (hC : 0 < C)
    (hMatrix : ∀ n, (rootClock q R n : ℝ) ≤ C*((max 1 n : ℕ):ℝ)^ω) :
    ∃ K > 0, ∀ depth, (inverseClock q R extra depth : ℝ) ≤ K*((2:ℝ)^depth)^ω := by
  let ρ : ℝ := (2:ℝ)^ω
  let A : ℝ := 6*C+6+2*(extra:ℝ)
  let K : ℝ := 23+A*ρ/(ρ-2)
  have hρ : 2 < ρ := by
    dsimp [ρ]
    have h : (2:ℝ)^(1:ℝ) < (2:ℝ)^ω :=
      (Real.rpow_lt_rpow_left_iff (by norm_num)).mpr (by linarith)
    simpa using h
  have hA : 0 < A := by dsimp [A];positivity
  have hK : 0 < K := by dsimp [K];positivity
  have hKBase : 23 ≤ K := by
    have h : 0 ≤ A*ρ/(ρ-2) := by positivity
    dsimp [K]
    linarith
  have hKStep : 2*K+A*ρ ≤ K*ρ := by
    have hDen : ρ-2 ≠ 0 := by linarith
    have hIdentity : K*(ρ-2) = 23*(ρ-2)+A*ρ := by dsimp [K];field_simp
    nlinarith only [hIdentity,hρ]
  have hBound : ∀ depth, (inverseClock q R extra depth : ℝ) ≤ K*ρ^depth := by
    intro depth
    induction depth with
    | zero => simpa [inverseClock] using hKBase
    | succ depth ih =>
      have hNat : (1:ℕ) ≤ 2^depth := Nat.one_le_pow _ _ (by decide)
      have hMatrixStep := hMatrix (2^depth)
      rw [Nat.max_eq_right hNat] at hMatrixStep
      have hCast : ((2^depth:ℕ):ℝ) = (2:ℝ)^depth := by norm_cast
      rw [hCast,←Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2)] at hMatrixStep
      change (rootClock q R (2^depth):ℝ) ≤ C*ρ^depth at hMatrixStep
      have hOne : 1 ≤ ρ^(depth+1) := one_le_pow₀ (by linarith : 1 ≤ ρ)
      have hMonotone : ρ^depth ≤ ρ^(depth+1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ ρ)
      have hDimension : ((2^(depth+1):ℕ):ℝ)*((2^(depth+1):ℕ):ℝ) ≤ ρ^(depth+1) := by
        have hBase : (1:ℝ) ≤ (2:ℝ)^(depth+1) := one_le_pow₀ (by norm_num)
        calc
          _ = ((2:ℝ)^(depth+1))^(2:ℝ) := by push_cast;rw [Real.rpow_two];ring
          _ ≤ ((2:ℝ)^(depth+1))^ω := Real.rpow_le_rpow_of_exponent_le hBase hω.le
          _ = _ := (Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2) _ _).symm
      have hMatrixParent : (rootClock q R (2^depth):ℝ) ≤ C*ρ^(depth+1) :=
        hMatrixStep.trans (mul_le_mul_of_nonneg_left hMonotone hC.le)
      have hOverhead := mul_le_mul_of_nonneg_left hDimension (Nat.cast_nonneg extra)
      have hExtra := mul_le_mul_of_nonneg_left hOne (Nat.cast_nonneg extra)
      have hCallConstant := mul_le_mul_of_nonneg_left hOne (by norm_num : (0:ℝ) ≤ 6)
      have hRecurrence : (inverseClock q R extra (depth+1):ℝ) ≤
          2*(K*ρ^depth)+A*ρ^(depth+1) := by
        simp only [inverseClock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
        dsimp only [A]
        nlinarith only [ih,hMatrixParent,hOverhead,hExtra,hCallConstant]
      calc
        _ ≤ 2*(K*ρ^depth)+A*ρ^(depth+1) := hRecurrence
        _ = (2*K+A*ρ)*ρ^depth := by rw [pow_succ];ring
        _ ≤ (K*ρ)*ρ^depth := mul_le_mul_of_nonneg_right hKStep (by positivity)
        _ = K*ρ^(depth+1) := by rw [pow_succ];ring
  refine ⟨K,hK,?_⟩
  intro depth
  simpa only [ρ,Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2)] using hBound depth

theorem inverseClock_strict_exponent (q R extra : ℕ) (p : ℝ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ) < (q:ℝ)^p) :
    ∃ ω, 2 < ω ∧ ω < p ∧ ∃ K > 0, ∀ depth,
      (inverseClock q R extra depth : ℝ) ≤ K*((2:ℝ)^depth)^ω := by
  obtain ⟨ω,hTwo,hω,C,hC,hMatrix⟩ := exists_matrix_clock_exponent q R p hq hRank hGap
  obtain ⟨K,hK,hClock⟩ := inverseClock_real_bound q R extra ω C hTwo hC hMatrix
  exact ⟨ω,hTwo,hω,K,hK,hClock⟩

end NLAFastGramInverseRuntime
