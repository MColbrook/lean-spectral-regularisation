module

public import SpectralRegularisation.Implementation.PolynomialMatrixCoefficientEvaluationWork
public import SpectralRegularisation.Implementation.PolynomialMatrixCoefficientPointWork
public import SpectralRegularisation.Implementation.PolynomialMatrixCoefficientInterpolationWork

@[expose] public section

noncomputable section
namespace NLAPolynomialMatrixCoefficientFrame
open DeterministicSpectralRegularisation
open NLAPolynomialMatrixCoefficientData NLAPolynomialMatrixCoefficientLayout
open NLAPolynomialMatrixCoefficientEvaluation

def Frame (B top : ℕ) (memory initial : ℕ → ℝ) : Prop :=
  ∀ z, z<B ∨ top ≤ z → memory z=initial z

theorem frame_trans (B top : ℕ) (first second third : ℕ → ℝ)
    (h1 : Frame B top second first) (h2 : Frame B top third second) : Frame B top third first := by
  intro z hz
  exact (h2 z hz).trans (h1 z hz)

theorem frame_of_two (B top a ae b be : ℕ) (memory initial : ℕ → ℝ)
    (ha : B ≤ a) (hb : B ≤ b) (hae : ae ≤ top) (hbe : be ≤ top)
    (h : ∀ z, (z<a ∨ ae ≤ z) → (z<b ∨ be ≤ z) → memory z=initial z) :
    Frame B top memory initial := by
  intro z hz
  rcases hz with hz|hz
  · exact h z (Or.inl (by omega)) (Or.inl (by omega))
  · exact h z (Or.inr (by omega)) (Or.inr (by omega))

theorem frame_of_three (B top a ae b be c ce : ℕ) (memory initial : ℕ → ℝ)
    (ha : B ≤ a) (hb : B ≤ b) (hc : B ≤ c)
    (hae : ae ≤ top) (hbe : be ≤ top) (hce : ce ≤ top)
    (h : ∀ z, (z<a ∨ ae ≤ z) → (z<b ∨ be ≤ z) → (z<c ∨ ce ≤ z) → memory z=initial z) :
    Frame B top memory initial := by
  intro z hz
  rcases hz with hz|hz
  · exact h z (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  · exact h z (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))

theorem evaluation_regions (K q R B k N : ℕ) (right : Bool) :
    B ≤ evaluationBase right B k N ∧ B ≤ nodeBase B k N ∧ B ≤ scalarArena B k N ∧
    evaluationBase right B k N+2*(k*k)*samples N ≤ endAddress K q R B k N ∧
    nodeBase B k N+2*samples N ≤ endAddress K q R B k N ∧
    NLAIntegerNodeMultipoint.endAddress K N (samples N) (scalarArena B k N) ≤ endAddress K q R B k N := by
  have hbases := table_bases_ge B k N
  have ho : evaluationBase right B k N=leftBase B k N ∨ evaluationBase right B k N=rightBase B k N := by
    cases right
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hLower : B ≤ evaluationBase right B k N := by rcases ho with h|h <;> rw [h] <;> omega
  have hOut := values_end_before_nodes B k N (evaluationBase right B k N) ho
  have hArena : nodeBase B k N+2*samples N=scalarArena B k N := rfl
  dsimp only [endAddress]
  omega

theorem point_regions (K q R B k N : ℕ) :
    B ≤ productBase B k N ∧
    B ≤ NLAPolynomialMatrixPointLayout.temporaryA (productBase B k N) k (samples N) ∧
    NLAPolynomialMatrixPointLayout.valuesEnd (productBase B k N) k (samples N) ≤ endAddress K q R B k N ∧
    NLAPolynomialMatrixPointLayout.endAddress q R (productBase B k N) k (samples N) ≤ endAddress K q R B k N := by
  have hbases := table_bases_ge B k N
  have hOut := coefficient_end_before_nodes B k N
  have hBoundary := (table_boundaries B k N).2.2
  have hArena : nodeBase B k N+2*samples N=scalarArena B k N := rfl
  dsimp only [NLAPolynomialMatrixPointLayout.temporaryA,NLAPolynomialMatrixPointLayout.valuesEnd,endAddress]
  omega

theorem interpolation_regions (K q R B k N : ℕ) :
    B ≤ coefficientBase B k N ∧
    B ≤ NLAPolynomialArrayInterpolationData.temporaryValues (coefficientBase B k N) (k*k) (samples N) ∧
    NLAPolynomialArrayInterpolationData.valuesEnd (coefficientBase B k N) (k*k) (samples N) ≤ endAddress K q R B k N ∧
    NLAPolynomialArrayInterpolationData.endAddress K (coefficientBase B k N) (k*k) (samples N) ≤ endAddress K q R B k N := by
  have hbases := table_bases_ge B k N
  have hOut := coefficient_end_before_nodes B k N
  have hArena : nodeBase B k N+2*samples N=scalarArena B k N := rfl
  have hComm : 2*samples N*(k*k)=2*(k*k)*samples N := by ring
  dsimp only [NLAPolynomialArrayInterpolationData.temporaryValues,NLAPolynomialArrayInterpolationData.valuesEnd,endAddress]
  rw [hComm]
  omega

end NLAPolynomialMatrixCoefficientFrame
