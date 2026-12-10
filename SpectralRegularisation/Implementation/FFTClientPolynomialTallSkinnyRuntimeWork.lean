module

/- Attributed logarithmic adaptation of PolynomialTallSkinnyRuntimeWork.lean; original
source SHA256 3ac43bf53567f23d89ef24f1a5d81f348c3d125f54bc6f078496765cf34a5355. Uses the
checked quotient-FFT clocks, retaining coefficient logarithms and a literal linear
coefficient count. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyClockWork
public import SpectralRegularisation.Implementation.FFTClientCoefficientLogRuntimeWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyRuntime
open NLAFFTClientPolynomialTallSkinnyData NLAFFTClientPolynomialTallSkinnyExecution
open NLAFFTClientPolynomialTallSkinnyClock NLAThinProductBlocking
open NLAFFTClientScalarLogBounds

theorem linear_tile_bound (L : Layout) :
    linearTileWork L ≤ 2*(L.order*L.order+1)*(L.inputCount+2) := by
  have hOrder : L.order ≤ L.order*L.order+1 := by
    by_cases hw : L.order=0
    · simp only [hw,Nat.zero_mul,Nat.zero_add,Nat.zero_le]
    · have hOne : 1≤L.order := by omega
      have hm:=Nat.mul_le_mul_left L.order hOne
      nlinarith only [hm]
  dsimp only [linearTileWork,cells]
  nlinarith only [hOrder,Nat.zero_le L.inputCount,Nat.zero_le (L.order*L.order*L.inputCount)]

/-- The finite grid's actual derived clock. The scalar polynomial exponent
is retained explicitly and no stopped-core or displacement rate is inferred. -/
theorem grid_clock_bound_separated (q R : ℕ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ)<(q:ℝ)^(119/50:ℝ)) :
    ∃ ω C : ℝ, 2<ω ∧ ω<(119/50:ℝ) ∧ 0<C ∧ ∀ (K : ℕ) (L : Layout),
      0<L.order → L.cols≤L.order → L.keep≤2*L.inputCount+1 →
      (gridClock K q R L:ℝ) ≤
        C*((blockCount L.rows L.order+1)*(blockCount L.inner L.order+1):ℕ)*
          (logSize (L.inputCount+2):ℝ)^5*
          (((L.order*L.order+1:ℕ):ℝ)*(L.inputCount+2:ℕ)+
            (L.inputCount+2:ℕ)*(max 1 L.order:ℕ)^ω) := by
  obtain ⟨ω,C,hω,hωp,hC,hCoeff⟩:=
    NLAFFTClientCoefficientLogRuntime.coefficient_clock_separated q R hq hRank hGap
  refine ⟨ω,C+8000,hω,hωp,by positivity,?_⟩
  intro K L hw hCols hKeep
  let S : ℕ:=L.inputCount+2
  let F : ℝ:=(logSize S:ℝ)^5
  let E : ℝ:=((L.order*L.order+1:ℕ):ℝ)*(S:ℝ)+
    (S:ℝ)*(max 1 L.order:ℕ)^ω
  let B : ℕ:=(blockCount L.rows L.order+1)*(blockCount L.inner L.order+1)
  have hS : 0<S := by dsimp only [S];omega
  have hF : 1≤F := by
    change (1:ℝ) ≤ (logSize S:ℝ)^5
    have h := Nat.pow_le_pow_left ((by decide : 1≤8).trans (logSize_ge S)) 5
    simp only [one_pow] at h
    exact_mod_cast h
  have hE : 0≤E := by dsimp only [E];positivity
  have hFirst : ((L.order*L.order+1:ℕ):ℝ)*(S:ℝ) ≤ E := by
    dsimp only [E]
    exact le_add_of_nonneg_right (by positivity)
  have hD : (linearTileWork L:ℝ) ≤ 2*((L.order*L.order+1:ℕ):ℝ)*(S:ℝ) := by
    exact_mod_cast linear_tile_bound L
  have hFE : E≤F*E := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hF hE
  have hExtra : 4000*(linearTileWork L:ℝ)≤8000*F*E := by
    nlinarith only [hD,hFirst,hFE]
  have hc :=hCoeff K L.order L.inputCount
  change (NLAFFTClientPolynomialMatrixCoefficientExecution.coefficientClock K q R L.order L.inputCount:ℝ) ≤ C*F*E at hc
  have hCombined :
      (NLAFFTClientPolynomialMatrixCoefficientExecution.coefficientClock K q R L.order L.inputCount:ℝ)+
        4000*(linearTileWork L:ℝ) ≤ (C+8000)*F*E := by
    nlinarith only [hc,hExtra]
  have hGrid : (gridClock K q R L:ℝ) ≤ (B:ℝ)*
      ((NLAFFTClientPolynomialMatrixCoefficientExecution.coefficientClock K q R L.order L.inputCount:ℝ)+
        4000*(linearTileWork L:ℝ)) := by
    exact_mod_cast grid_clock_block_bound K q R L hw hCols hKeep
  exact hGrid.trans ((mul_le_mul_of_nonneg_left hCombined (Nat.cast_nonneg B)).trans_eq (by dsimp only [B,F,E,S];ring))

end NLAFFTClientPolynomialTallSkinnyRuntime

