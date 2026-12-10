module

/- Attributed source port of PolynomialMatrixCoefficientFrameWork; original pinned source SHA256 1398a24e7a2ffb3b2fe8028b1cf9ad35f85dbccc19334bfa2e3c8a42a53c0f6d. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMatrixCoefficientEvaluationWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialMatrixCoefficientPointWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialMatrixCoefficientInterpolationWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialMatrixCoefficientFrame
open DeterministicSpectralRegularisation
open NLAFFTClientPolynomialMatrixCoefficientData NLAFFTClientPolynomialMatrixCoefficientLayout
open NLAFFTClientPolynomialMatrixCoefficientEvaluation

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
    NLAFFTClientIntegerNodeMultipoint.endAddress K N (samples N) (scalarArena B k N) ≤ endAddress K q R B k N := by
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
    B ≤ NLAFFTClientPolynomialArrayInterpolationData.temporaryValues (coefficientBase B k N) (k*k) (samples N) ∧
    NLAFFTClientPolynomialArrayInterpolationData.valuesEnd (coefficientBase B k N) (k*k) (samples N) ≤ endAddress K q R B k N ∧
    NLAFFTClientPolynomialArrayInterpolationData.endAddress K (coefficientBase B k N) (k*k) (samples N) ≤ endAddress K q R B k N := by
  have hbases := table_bases_ge B k N
  have hOut := coefficient_end_before_nodes B k N
  have hArena : nodeBase B k N+2*samples N=scalarArena B k N := rfl
  have hComm : 2*samples N*(k*k)=2*(k*k)*samples N := by ring
  dsimp only [NLAFFTClientPolynomialArrayInterpolationData.temporaryValues,NLAFFTClientPolynomialArrayInterpolationData.valuesEnd,endAddress]
  rw [hComm]
  omega

end NLAFFTClientPolynomialMatrixCoefficientFrame
