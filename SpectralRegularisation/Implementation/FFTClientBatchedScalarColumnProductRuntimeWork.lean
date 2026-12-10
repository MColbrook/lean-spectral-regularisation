module

/- Attributed logarithmic adaptation of BatchedScalarColumnProductRuntimeWork.lean; original
source SHA256 1fce59a1d6c18f7ae33dae4fe977cb371a18848788fcb0cd54bbf95f38f789f2. Uses the
checked quotient-FFT clocks, retaining coefficient logarithms and a literal linear
coefficient count. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedScalarColumnProductExecutionWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyRuntimeWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedScalarColumnProductRuntime
open NLAFFTClientBatchedScalarColumnProductData NLAFFTClientBatchedScalarColumnProductExecution
open NLAFFTClientScalarLogBounds

theorem clock_bound (q R : ℕ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ)<(q:ℝ)^(119/50:ℝ)) :
    ∃ C : ℝ,0<C ∧ ∀ (K : ℕ) (L : Layout),L.keep ≤ 2*L.count+1 →
      (clock K q R L:ℝ) ≤ C*((L.rows+1)*(L.inner+1):ℕ)*
        (logSize (L.count+2):ℝ)^5*
        (L.count+2:ℕ) := by
  obtain ⟨omega,C,_ho,_hop,hC,hGrid⟩:=
    NLAFFTClientPolynomialTallSkinnyRuntime.grid_clock_bound_separated q R hq hRank hGap
  refine ⟨3*C+12,by positivity,?_⟩
  intro K L hKeep
  let B : ℕ:=(L.rows+1)*(L.inner+1)
  let S : ℕ:=L.count+2
  let F : ℝ:=(logSize S:ℝ)^5
  let V : ℝ:=(S:ℝ)
  have hS : 0<S := by dsimp only [S];omega
  have hB : (1:ℝ)≤B := by dsimp only [B];exact_mod_cast (show 1≤(L.rows+1)*(L.inner+1) by nlinarith)
  have hF : 1≤F := by
    change (1:ℝ) ≤ (logSize S:ℝ)^5
    have h := Nat.pow_le_pow_left ((by decide : 1≤8).trans (logSize_ge S)) 5
    simp only [one_pow] at h
    exact_mod_cast h
  have hSV : (S:ℝ)≤V:=le_rfl
  have hV : 1≤V := by
    have hs : (1:ℝ)≤S:=by exact_mod_cast hS
    linarith
  have hg:=hGrid K (gridLayout L) (by change 0<(1:ℕ);decide)
    (by change (1:ℕ)≤1;decide) hKeep
  have hg' : (NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R (gridLayout L):ℝ) ≤
      C*(B:ℝ)*F*(2*V+(S:ℝ)) := by
    simpa [gridLayout,NLAThinProductBlocking.blockCount,B,F,V,S] using hg
  have hTerm : 2*V+(S:ℝ)≤3*V := by linarith only [hSV]
  have hMain : (NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R (gridLayout L):ℝ) ≤
      3*C*(B:ℝ)*F*V := hg'.trans ((mul_le_mul_of_nonneg_left hTerm
        (show 0≤C*(B:ℝ)*F by positivity)).trans_eq (by ring))
  have hOne : (1:ℝ)≤(B:ℝ)*F*V := by
    calc
      1=1*1*1:=by norm_num
      _≤(B:ℝ)*F*V:=by gcongr
  change (clock K q R L:ℝ) ≤ (3*C+12)*(B:ℝ)*F*V
  simp only [clock,Nat.cast_add,Nat.cast_ofNat]
  nlinarith only [hMain,hOne]

theorem clock_bound_one_side (q R : ℕ) (hq : 2 ≤ q)
    (hRank : q*q ≤ R) (hGap : (R:ℝ)<(q:ℝ)^(119/50:ℝ)) :
    ∃ C : ℝ,0<C ∧ ∀ (K : ℕ) (L : Layout),L.keep ≤ 2*L.count+1 →
      (L.rows≤1 ∨ L.inner≤1) →
      (clock K q R L:ℝ) ≤ C*(L.rows+L.inner+1:ℕ)*
        (logSize (L.count+2):ℝ)^5*
        (L.count+2:ℕ) := by
  obtain ⟨C,hC,h⟩:=clock_bound q R hq hRank hGap
  refine ⟨2*C,by positivity,?_⟩
  intro K L hKeep hSide
  have hCount : (L.rows+1)*(L.inner+1)≤2*(L.rows+L.inner+1) := by
    rcases hSide with hSide|hSide <;> nlinarith only [hSide]
  have hCountR : (((L.rows+1)*(L.inner+1):ℕ):ℝ)≤2*(L.rows+L.inner+1:ℕ) := by exact_mod_cast hCount
  apply (h K L hKeep).trans
  calc
    _≤C*(2*(L.rows+L.inner+1:ℕ))*(logSize (L.count+2):ℝ)^5*
        (L.count+2:ℕ) := by gcongr
    _= _ := by ring

end NLAFFTClientBatchedScalarColumnProductRuntime
