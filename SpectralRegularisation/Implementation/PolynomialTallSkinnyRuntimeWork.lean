module

public import SpectralRegularisation.Implementation.PolynomialTallSkinnyClockWork
public import SpectralRegularisation.Implementation.PolynomialMatrixCoefficientRuntimeWork

@[expose] public section

noncomputable section
namespace NLAPolynomialTallSkinnyRuntime
open NLAPolynomialTallSkinnyData NLAPolynomialTallSkinnyExecution
open NLAPolynomialTallSkinnyClock NLAThinProductBlocking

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
theorem grid_clock_bound_separated (M q R : ℕ) (hM : 0<M) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ)<(q:ℝ)^(119/50:ℝ)) :
    ∃ ω C : ℝ, 2<ω ∧ ω<(119/50:ℝ) ∧ 0<C ∧ ∀ (L : Layout),
      0<L.order → L.cols≤L.order → L.keep≤2*L.inputCount+1 →
      (gridClock (2^M) q R L:ℝ) ≤
        C*((blockCount L.rows L.order+1)*(blockCount L.inner L.order+1):ℕ)*
          ((Nat.clog 2 (L.inputCount+2):ℝ)+8)^2*
          (((L.order*L.order+1:ℕ):ℝ)*(L.inputCount+2:ℕ)^NLAPolynomialClientRuntime.exponent M+
            (L.inputCount+2:ℕ)*(max 1 L.order:ℕ)^ω) := by
  obtain ⟨ω,C,hω,hωp,hC,hCoeff⟩:=
    NLAPolynomialMatrixCoefficientRuntime.coefficient_clock_bound_separated M q R hM hq hRank hGap
  refine ⟨ω,C+8000,hω,hωp,by positivity,?_⟩
  intro L hw hCols hKeep
  let S : ℕ:=L.inputCount+2
  let F : ℝ:=((Nat.clog 2 S:ℝ)+8)^2
  let E : ℝ:=((L.order*L.order+1:ℕ):ℝ)*(S:ℝ)^NLAPolynomialClientRuntime.exponent M+
    (S:ℝ)*(max 1 L.order:ℕ)^ω
  let B : ℕ:=(blockCount L.rows L.order+1)*(blockCount L.inner L.order+1)
  have hS : 0<S := by dsimp only [S];omega
  have hF : 1≤F := by
    have hn : (0:ℝ)≤Nat.clog 2 S:=Nat.cast_nonneg _
    dsimp only [F]
    nlinarith only [hn]
  have hE : 0≤E := by dsimp only [E];positivity
  have hPower : (S:ℝ)≤(S:ℝ)^NLAPolynomialClientRuntime.exponent M :=
    NLAPolynomialClientRuntime.natural_le_power M S hS
  have hFirst : ((L.order*L.order+1:ℕ):ℝ)*(S:ℝ) ≤ E := by
    have hMul:=mul_le_mul_of_nonneg_left hPower (show (0:ℝ)≤(L.order*L.order+1:ℕ) by positivity)
    dsimp only [E]
    have hSecond : (0:ℝ)≤(S:ℝ)*(max 1 L.order:ℕ)^ω := by positivity
    linarith only [hMul,hSecond]
  have hD : (linearTileWork L:ℝ) ≤ 2*((L.order*L.order+1:ℕ):ℝ)*(S:ℝ) := by
    exact_mod_cast linear_tile_bound L
  have hFE : E≤F*E := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hF hE
  have hExtra : 4000*(linearTileWork L:ℝ)≤8000*F*E := by
    nlinarith only [hD,hFirst,hFE]
  have hc :=hCoeff L.order L.inputCount
  change (NLAPolynomialMatrixCoefficientExecution.coefficientClock (2^M) q R L.order L.inputCount:ℝ) ≤ C*F*E at hc
  have hCombined :
      (NLAPolynomialMatrixCoefficientExecution.coefficientClock (2^M) q R L.order L.inputCount:ℝ)+
        4000*(linearTileWork L:ℝ) ≤ (C+8000)*F*E := by
    nlinarith only [hc,hExtra]
  have hGrid : (gridClock (2^M) q R L:ℝ) ≤ (B:ℝ)*
      ((NLAPolynomialMatrixCoefficientExecution.coefficientClock (2^M) q R L.order L.inputCount:ℝ)+
        4000*(linearTileWork L:ℝ)) := by
    exact_mod_cast grid_clock_block_bound (2^M) q R L hw hCols hKeep
  exact hGrid.trans ((mul_le_mul_of_nonneg_left hCombined (Nat.cast_nonneg B)).trans_eq (by dsimp only [B,F,E,S];ring))

end NLAPolynomialTallSkinnyRuntime

