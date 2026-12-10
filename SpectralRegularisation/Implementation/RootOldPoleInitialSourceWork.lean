module

public import SpectralRegularisation.Implementation.RootOldPoleInitialGeometryWork
public import SpectralRegularisation.Implementation.RootOldPoleOneColumnWork
public import SpectralRegularisation.Implementation.RootSeedInitialEnvelopeWork

@[expose] public section

/-! Construct the full mathematical SourceData for the initial reference
from seed, normalization, flat-vector and radius facts. Its true spectrum
is obtained from characteristic factorization; no future computed roots,
source-data record, separation bound or successful trace is an input.
The physical transport of these facts from execution remains separate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialSource
open DeterministicSpectralRegularisation Matrix Polynomial WithLp
  NLARootOldPoleDirections NLARootOldPoleFrobenius NLARootOldPoleDiscriminant
  NLARootOldPoleInitialBounds NLARootOldPoleReferenceDistance
  NLARootOldPoleInitialGeometry NLARootOldPoleFlatAlgebra NLARootOldPoleOneColumn
  NLARootSeedTriangularSubstitutionBounds NLAResolventTrueVectors
open scoped BigOperators Matrix.Norms.L2Operator

def initialCore {n : ℕ} (X Y : CMatrix n) (L : ℕ) (delta radius c : ℝ) : ℝ :=
  updateScale n L delta radius*fieldScale X*fieldScale Y*c^2

theorem exists_initial_source_data {n L m : ℕ} (delta radius : ℝ)
    (hn : 2 ≤ n) (hL : 1 ≤ L) (hm : 1 ≤ m) (hd : 0 < delta) (hu : delta < 1/2)
    (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) (hr : 0 < radius) (hrOne : radius ≤ 1)
    (hNext : delta^2*(m:ℝ)/((2:ℝ)^40*(n:ℝ)^2*(L:ℝ)) < (2*radius)^2)
    (A B Xold Yold X Y : CMatrix n) (values q : Fin n → ℂ) (c gamma : ℝ)
    (hA : ‖A‖ ≤ 1) (hSeed : ‖B-A‖ < delta/4)
    (hRaw : ‖Xold‖*‖Yold‖ ≤ (51/50:ℝ)*(scale n 4 (delta/(8*(n:ℝ))))^(4*n+1))
    (hRight : ‖X‖ ≤ (n:ℝ)) (hLeft : ‖Y‖ ≤ 2*(n:ℝ)*(‖Xold‖*‖Yold‖))
    (hXH : ‖X‖ ≤ (2:ℝ)^((256*n*L)^8)) (hYH : ‖Y‖ ≤ (2:ℝ)^((256*n*L)^8))
    (hXY : X*Y=1) (hYX : Y*X=1) (hB : B=X*diagonal values*Y)
    (hDifference : ∀ i j,i≠j → delta/(8*(n:ℝ)) ≤ ‖values i-values j‖)
    (hOld : ∀ i,‖values i‖ ≤ 2) (hc : 0 < c) (hq : ∀ i,q i=(1:ℂ)/(c:ℂ))
    (hQ : ‖(toLp 2 q : EuclideanSpace ℂ (Fin n))‖ ≤ 1)
    (hGamma : gamma=(n:ℝ)/c^2) (hGammaLower : (1/4:ℝ) ≤ gamma)
    (hGram : (column q)ᴴ*column q=diagonal (fun _ : Fin 1=>(gamma:ℂ))) :
    ∃ D : SourceData n 1 1,
      D.B=initialMatrix B X Y L delta radius ∧ D.X₀=X ∧ D.W₀=Y ∧ D.eigenvals=values ∧
      D.Q=column q ∧ D.S=column q ∧ D.F=core (initialCore X Y L delta radius c) ∧
      D.H=(2:ℝ)^((256*n*L)^8) ∧ D.γR=(fun _=>gamma) ∧ D.γL=(fun _=>gamma) ∧
      ‖D.B-A‖ < delta/3 ∧ 8*paperG0 n delta ≤ ‖D.B.charpoly.discr‖ := by
  have hn1 : 1 ≤ n := by omega
  have hu1 : delta ≤ 1 := by linarith only [hu]
  have hN0 : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let Bnew:=initialMatrix B X Y L delta radius
  let K:=initialCore X Y L delta radius c
  have hGeometry:=initial_matrix_geometry delta radius hn hL hd hu hr A B X Y values hA hSeed hYX hB hDifference
  obtain ⟨roots,hFactor⟩:=exists_charpoly_root_factorization Bnew
  have hRootNorm (i : Fin n) : ‖roots i‖ ≤ 2 := by
    have hRoot : Bnew.charpoly.IsRoot (roots i) := by
      rw [Polynomial.IsRoot,hFactor,Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    exact (NLASpectralBounds.charpoly_root_norm_le_matrix_norm Bnew _ hRoot).trans hGeometry.2.1
  have hPole:=initial_old_pole_bounds delta radius hn hL hm hd hu1 hCover hr hrOne hNext
    B Xold Yold X Y values roots hRaw hRight hLeft hXY hYX hB hDifference hOld hRootNorm hFactor
  have hG : 0 < paperG0 n delta := by unfold paperG0;positivity
  have hLower : paperG0 n delta ≤ ‖Bnew.charpoly.discr‖ := by
    have h:=hGeometry.2.2.1
    linarith only [h,hG]
  have hGaps:=initial_root_gap_bounds delta hn hL hd hCover Bnew roots hFactor hGeometry.2.1 hLower
  obtain ⟨hSigma,hSigmaBudget,_⟩:=update_scale_geometry delta radius hn1 hL hd hu hr
  have hSigmaOne : updateScale n L delta radius ≤ 1 := by linarith only [hSigmaBudget,hu]
  have hC2 : c^2 ≤ 4*(n:ℝ) := scale_squared_le n c hc (by rw [←hGamma];exact hGammaLower)
  have hK : 0 < K := core_positive _ _ _ _ hSigma (field_scale_positive hn1 X) (field_scale_positive hn1 Y) hc
  have hKFour : K ≤ 4 := core_le_four n _ _ _ _
    (field_scale_positive hn1 X).le (field_scale_positive hn1 Y).le hSigma.le hSigmaOne
    (field_scale_le_one hn1 Y) (field_scale_n_le_one hn1 X) hC2
  have hColumn : ‖column q‖ ≤ 1 := by rw [column_norm];exact hQ
  have hEnvelope:=NLARootSeedInitialEnvelope.dyadic_envelope n L delta hn hd hu1 hCover
  have hF : ‖core K‖ ≤ (2:ℝ)^((256*n*L)^8) := by
    rw [core_norm,abs_of_nonneg hK.le]
    exact hKFour.trans ((by norm_num : (4:ℝ) ≤ 100).trans hEnvelope.1)
  have hMatrix : Bnew=X*(diagonal values+column q*core K*(column q)ᴴ)*Y :=
    (flat_coordinate_update B X Y values q hB c (fieldScale X) (fieldScale Y)
      (updateScale n L delta radius) (ne_of_gt hc) hq).symm
  let D : SourceData n 1 1 := {
    B:=Bnew
    X₀:=X
    W₀:=Y
    eigenvals:=values
    μ:=roots
    Q:=column q
    F:=core K
    S:=column q
    H:=(2:ℝ)^((256*n*L)^8)
    γR:=fun _=>gamma
    γL:=fun _=>gamma
    dimension:=hn
    inverse:=hYX
    matrix:=hMatrix
    factor:=hFactor
    simple:=hGeometry.2.2.2
    matrixNorm:=hGeometry.2.1
    referenceNorm:=hOld
    H_large:=hEnvelope.1
    dimension_H:=hEnvelope.2.1
    rightRank:=hn1
    leftRank:=hn1
    Q_norm:=hColumn
    S_norm:=hColumn
    F_norm:=hF
    X_norm:=hXH
    W_norm:=hYH
    gaps:=hGaps
    away:=fun i j=>(hPole i j).1
    referenceDistances:=fun i j=>(hPole i j).2
    rightGram:=hGram
    leftGram:=hGram
    rightGramLower:=fun _=>hGammaLower
    leftGramLower:=fun _=>hGammaLower }
  exact ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hGeometry.1,hGeometry.2.2.1⟩

end NLARootOldPoleInitialSource
end
