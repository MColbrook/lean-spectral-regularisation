module

public import SpectralRegularisation.Implementation.RootOldPoleEnvelopeAlgebraWork
public import SpectralRegularisation.Implementation.RootOldPoleRadiusDyadicWork
public import SpectralRegularisation.Implementation.RootOldPoleBasisDyadicWork

@[expose] public section

/-! Derive the original manuscript H bounds on both kinds of root
distance. Seed/normalization/radius inputs remain explicit mathematical
consumer premises, to be discharged by their actual executed producers.
There is no new separation oracle and the exponent of H is unchanged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleReferenceDistance
open DeterministicSpectralRegularisation Matrix Polynomial
  NLARootOldPoleDirections NLARootOldPoleFrobenius NLARootOldPoleDiscriminant
  NLARootOldPoleDyadicScale NLARootOldPoleEnvelopeAlgebra
  NLARootOldPoleRadiusDyadic NLARootOldPoleBasisDyadic
  NLARootOldPoleRootGap NLARootOldPoleSeparation
  NLARootSeedTriangularSubstitutionBounds NLARootSeedTriangularSubstitutionDyadic
open scoped BigOperators Matrix.Norms.L2Operator

def paperG0 (n : ℕ) (delta : ℝ) : ℝ := (delta/(8*(n:ℝ)))^(n*(n-1))/16

def updateScale (n L : ℕ) (delta radius : ℝ) : ℝ :=
  starterScale n (min radius (delta/((2:ℝ)^30*(n:ℝ)^2*(L:ℝ)))) (paperG0 n delta)

theorem pole_distance_dyadic (sigma a b gap distance : ℝ) (n s e L : ℕ)
    (hs : ((2:ℝ)^s)⁻¹ ≤ sigma) (ha : ((2:ℝ)^e)⁻¹ ≤ a)
    (hb : ((2:ℝ)^e)⁻¹ ≤ b) (hg : ((2:ℝ)^L)⁻¹ ≤ gap)
    (hDistance : sigma*a*b*gap^(n-1)/(4:ℝ)^(n-1) ≤ distance) :
    ((2:ℝ)^(s+2*e+L*(n-1)+2*(n-1)))⁻¹ ≤ distance := by
  have hSA:=mul_lower_dyadic sigma a s e hs ha
  have hSAB:=mul_lower_dyadic (sigma*a) b (s+e) e hSA hb
  have hPower:=pow_lower_dyadic gap L (n-1) hg
  have hNumerator:=mul_lower_dyadic (sigma*a*b) (gap^(n-1)) ((s+e)+e) (L*(n-1)) hSAB hPower
  have hDen : (4:ℝ)^(n-1) ≤ (2:ℝ)^(2*(n-1)) := by rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,←pow_mul]
  have hQuot:=div_lower_dyadic (sigma*a*b*gap^(n-1)) ((4:ℝ)^(n-1))
    (((s+e)+e)+L*(n-1)) (2*(n-1)) hNumerator (by positivity) hDen
  have h:=hQuot.trans hDistance
  simpa only [show (((s+e)+e)+L*(n-1))+2*(n-1)=s+2*e+L*(n-1)+2*(n-1) by omega] using h

theorem initial_old_pole_bounds {n L m : ℕ} (delta radius : ℝ)
    (hn : 2 ≤ n) (hL : 1 ≤ L) (hm : 1 ≤ m) (hd : 0 < delta) (hu : delta ≤ 1)
    (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) (hr : 0 < radius) (hrOne : radius ≤ 1)
    (hNext : delta^2*(m:ℝ)/((2:ℝ)^40*(n:ℝ)^2*(L:ℝ)) < (2*radius)^2)
    (B Xold Yold X Y : CMatrix n) (values roots : Fin n → ℂ)
    (hRaw : ‖Xold‖*‖Yold‖ ≤ (51/50:ℝ)*(scale n 4 (delta/(8*(n:ℝ))))^(4*n+1))
    (hRight : ‖X‖ ≤ (n:ℝ)) (hLeft : ‖Y‖ ≤ 2*(n:ℝ)*(‖Xold‖*‖Yold‖))
    (hXY : X*Y=1) (hYX : Y*X=1) (hB : B=X*diagonal values*Y)
    (hDifference : ∀ i j,i≠j → delta/(8*(n:ℝ)) ≤ ‖values i-values j‖)
    (hOld : ∀ i,‖values i‖ ≤ 2) (hRoots : ∀ i,‖roots i‖ ≤ 2)
    (hFactor : (B+(updateScale n L delta radius:ℂ) •
      outerProduct (rightDirection X (fieldScale X)) (leftDirection Y (fieldScale Y))).charpoly=
      ∏ i,(Polynomial.X-Polynomial.C (roots i))) :
    ∀ i j,roots i≠values j ∧ ‖roots i-values j‖⁻¹ ≤ (2:ℝ)^((256*n*L)^8) := by
  have hn1 : 1 ≤ n := by omega
  have hN0 : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let d := n*(n-1)
  let e := 3*L+2*(64*n*n*L+L+1)+1
  let s := (42+5*L)+(L*d+4)+10+13*L+3*d
  have hN:=cover_dimension n L delta hd hu hCover
  have hMin:=minimum_lower delta radius hn1 hL hm hd hu hCover hr hrOne hNext
  have hG:=gap_G0_dyadic delta hd hCover hn1
  have hSigma : ((2:ℝ)^s)⁻¹ ≤ updateScale n L delta radius :=
    starter_scale_dyadic hn1 hN _ _ hMin hG
  obtain ⟨hAlpha,hBeta⟩:=normalized_scales_dyadic delta hn hd hu hCover Xold Yold X Y hRaw hRight hLeft
  have hGap:=seed_gap_lower_cover delta hn1 hd hCover
  have hExp : s+2*e+L*(n-1)+2*(n-1) ≤ (256*n*L)^8 := by
    exact (pole_exponent_margin n L hn hL).trans (paper_exponent_margin n L hn hL)
  intro i j
  have hRawDistance:=old_pole_distance_lower B X Y values roots hXY hYX hB
    (fieldScale X) (fieldScale Y) (updateScale n L delta radius) (delta/(8*(n:ℝ)))
    (field_scale_positive hn1 X).le (field_scale_positive hn1 Y).le
    ((by positivity : (0:ℝ) ≤ ((2:ℝ)^s)⁻¹).trans hSigma) (by positivity)
    hDifference hOld hRoots hFactor j i
  have hLower:=pole_distance_dyadic (updateScale n L delta radius) (fieldScale X) (fieldScale Y)
    (delta/(8*(n:ℝ))) ‖roots i-values j‖ n s e L hSigma hAlpha hBeta hGap hRawDistance
  have hPositive : 0 < ‖roots i-values j‖ := lt_of_lt_of_le (by positivity) hLower
  exact ⟨sub_ne_zero.mp (norm_pos_iff.mp hPositive),reciprocal_distance_upper _ _ _ hLower hExp⟩

theorem initial_root_gap_bounds {n L : ℕ} (delta : ℝ) (hn : 2 ≤ n) (hL : 1 ≤ L)
    (hd : 0 < delta) (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L)
    (B : CMatrix n) (roots : Fin n → ℂ) (hFactor : B.charpoly=∏ i,(X-C (roots i)))
    (hB : ‖B‖ ≤ 2) (hD : paperG0 n delta ≤ ‖B.charpoly.discr‖) :
    ∀ i j,i≠j → ‖roots i-roots j‖⁻¹ ≤ (2:ℝ)^((256*n*L)^8) := by
  have hRoots (i : Fin n) : ‖roots i‖ ≤ 2 := by
    have hRoot : B.charpoly.IsRoot (roots i) := by
      rw [Polynomial.IsRoot,hFactor,Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    exact (NLASpectralBounds.charpoly_root_norm_le_matrix_norm B _ hRoot).trans hB
  have hG:=gap_G0_dyadic delta hd hCover (by omega : 1 ≤ n)
  have hDen : (4:ℝ)^(n*(n-1)) ≤ (2:ℝ)^(2*(n*(n-1))) := by rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,←pow_mul]
  have hDyadic:=div_lower_dyadic (paperG0 n delta) ((4:ℝ)^(n*(n-1)))
    (L*(n*(n-1))+4) (2*(n*(n-1))) hG (by positivity) hDen
  intro i j hij
  have hLower:=hDyadic.trans (charpoly_root_gap_lower hn B roots hFactor hRoots _ hD i j hij)
  exact reciprocal_distance_upper _ _ _ hLower
    ((gap_exponent_margin n L hn hL).trans (paper_exponent_margin n L hn hL))

end NLARootOldPoleReferenceDistance
end
