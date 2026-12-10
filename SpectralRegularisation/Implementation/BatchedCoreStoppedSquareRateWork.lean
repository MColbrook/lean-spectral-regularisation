module

public import SpectralRegularisation.Implementation.BatchedCoreStoppedGridClockWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreStoppedSquareRate
open NLABatchedCoreStoppedGridClock

theorem squareBudget_separated (M q R : ℕ) (hM : 0<M) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ)<(q:ℝ)^(119/50:ℝ)) :
    ∃ ω C : ℝ,2<ω ∧ ω<(119/50:ℝ) ∧ 0<C ∧ ∀ (g h : ℕ),0<g → 0<h →
      (squareBudget (2^M) q R g h:ℝ) ≤
        C*((Nat.clog 2 (h+2):ℝ)+8)^2*
          (((g*g+1:ℕ):ℝ)*(h+2:ℕ)^NLAPolynomialClientRuntime.exponent M+
            (h+2:ℕ)*(max 1 g:ℕ)^ω) := by
  obtain ⟨ω,C,hω,hωp,hC,hCoeff⟩:=
    NLAPolynomialMatrixCoefficientRuntime.coefficient_clock_bound_separated M q R hM hq hRank hGap
  refine ⟨ω,C+20000,hω,hωp,by positivity,?_⟩
  intro g h hg hh
  let S : ℕ:=h+2
  let F : ℝ:=((Nat.clog 2 S:ℝ)+8)^2
  let E : ℝ:=((g*g+1:ℕ):ℝ)*(S:ℝ)^NLAPolynomialClientRuntime.exponent M+
    (S:ℝ)*(max 1 g:ℕ)^ω
  have hS : 0<S := by dsimp only [S];omega
  have hF : 1 ≤ F := by
    have hc : (0:ℝ) ≤ Nat.clog 2 S := Nat.cast_nonneg _
    dsimp only [F]
    nlinarith only [hc]
  have hE : 0 ≤ E := by dsimp only [E];positivity
  have hPower : (S:ℝ) ≤ (S:ℝ)^NLAPolynomialClientRuntime.exponent M :=
    NLAPolynomialClientRuntime.natural_le_power M S hS
  have hH : (h:ℝ) ≤ (S:ℝ)^NLAPolynomialClientRuntime.exponent M := by
    have hs' : (h:ℝ) ≤ S := by exact_mod_cast (show h ≤ S by dsimp only [S];omega)
    exact hs'.trans hPower
  have hFirst : (g:ℝ)*(g:ℝ)*(h:ℝ) ≤ E := by
    have hm:=mul_le_mul_of_nonneg_left hH (show (0:ℝ) ≤ (g:ℝ)*(g:ℝ) by positivity)
    have hp : (0:ℝ) ≤ (S:ℝ)^NLAPolynomialClientRuntime.exponent M := by positivity
    have hSecond : (0:ℝ) ≤ (S:ℝ)*(max 1 g:ℕ)^ω := by positivity
    dsimp only [E]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    nlinarith only [hm,hp,hSecond]
  have hFE : E ≤ F*E := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hF hE
  have hSquare : (squareBudget (2^M) q R g h:ℝ) ≤
      (NLAPolynomialMatrixCoefficientExecution.coefficientClock (2^M) q R g h:ℝ)+
        20000*(g:ℝ)*(g:ℝ)*(h:ℝ) := by
    exact_mod_cast squareBudget_bound (2^M) q R g h hg hh
  have hc:=hCoeff g h
  change (NLAPolynomialMatrixCoefficientExecution.coefficientClock (2^M) q R g h:ℝ) ≤ C*F*E at hc
  change (squareBudget (2^M) q R g h:ℝ) ≤ (C+20000)*F*E
  nlinarith only [hSquare,hc,hFirst,hFE]

end NLABatchedCoreStoppedSquareRate
