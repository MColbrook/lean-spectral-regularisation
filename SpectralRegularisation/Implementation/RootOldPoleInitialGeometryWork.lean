module

public import SpectralRegularisation.Implementation.RootOldPoleReferenceDistanceWork
public import SpectralRegularisation.Implementation.RootOldPoleInitialBoundsWork

@[expose] public section

/-! Complete mathematical geometry of the first executed old-pole update.
All seed data are explicit here and are later supplied by the actual
seed certificate. Strict error, matrix norm and discriminant/simplicity
are derived together, without enlarging a coarse matrix norm bound. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialGeometry
open DeterministicSpectralRegularisation Matrix Polynomial WithLp
  NLARootOldPoleDirections NLARootOldPoleFrobenius NLARootOldPoleDiscriminant
  NLARootOldPoleReferenceDistance NLARootOldPoleInitialBounds
  NLARootOldPoleSeedDiscriminant
open scoped Matrix.Norms.L2Operator

def initialMatrix {n : ℕ} (B X Y : CMatrix n) (L : ℕ) (delta radius : ℝ) : CMatrix n :=
  B+(updateScale n L delta radius:ℂ) •
    outerProduct (rightDirection X (fieldScale X)) (leftDirection Y (fieldScale Y))

theorem update_scale_geometry {n L : ℕ} (delta radius : ℝ)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (hd : 0 < delta) (hu : delta < 1/2) (hr : 0 < radius) :
    0 < updateScale n L delta radius ∧ updateScale n L delta radius ≤ delta/1024 ∧
      min radius (delta/((2:ℝ)^30*(n:ℝ)^2*(L:ℝ))) < 1 := by
  have hN0 : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hL0 : (0:ℝ)<(L:ℝ) := by exact_mod_cast (show 0<L by omega)
  have hEta : 0 < delta/((2:ℝ)^30*(n:ℝ)^2*(L:ℝ)) := by positivity
  have hMin : 0 < min radius (delta/((2:ℝ)^30*(n:ℝ)^2*(L:ℝ))) := lt_min hr hEta
  have hG : 0 < paperG0 n delta := by unfold paperG0;positivity
  have hEtaBound:=eta_le_delta_div n L delta hn hL hd.le
  have hMinBound: min radius (delta/((2:ℝ)^30*(n:ℝ)^2*(L:ℝ))) ≤ delta/(2:ℝ)^30 :=
    (min_le_right _ _).trans hEtaBound
  have hRatio : delta/(2:ℝ)^30 ≤ delta/1024 :=
    div_le_div_of_nonneg_left hd.le (by norm_num) (by norm_num)
  have hMinOne : min radius (delta/((2:ℝ)^30*(n:ℝ)^2*(L:ℝ))) < 1 := by
    apply hMinBound.trans_lt
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^30)).mpr
    norm_num
    linarith only [hu]
  refine ⟨starter_scale_positive n hn _ _ hMin hG,?_,hMinOne⟩
  exact (starter_scale_le_h n hn _ _ hMin.le).trans (hMinBound.trans hRatio)

theorem initial_matrix_geometry {n L : ℕ} (delta radius : ℝ)
    (hn : 2 ≤ n) (hL : 1 ≤ L) (hd : 0 < delta) (hu : delta < 1/2) (hr : 0 < radius)
    (A B X Y : CMatrix n) (values : Fin n → ℂ)
    (hA : ‖A‖ ≤ 1) (hSeed : ‖B-A‖ < delta/4)
    (hYX : Y*X=1) (hB : B=X*diagonal values*Y)
    (hDifference : ∀ i j,i≠j → delta/(8*(n:ℝ)) ≤ ‖values i-values j‖) :
    ‖initialMatrix B X Y L delta radius-A‖ < delta/3 ∧
      ‖initialMatrix B X Y L delta radius‖ ≤ 2 ∧
      8*paperG0 n delta ≤ ‖(initialMatrix B X Y L delta radius).charpoly.discr‖ ∧
      (initialMatrix B X Y L delta radius).charpoly.Separable := by
  have hn1 : 1 ≤ n := by omega
  have hN0 : (0:ℝ)<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hL0 : (0:ℝ)<(L:ℝ) := by exact_mod_cast (show 0<L by omega)
  let h:=min radius (delta/((2:ℝ)^30*(n:ℝ)^2*(L:ℝ)))
  let G0:=paperG0 n delta
  let sigma:=updateScale n L delta radius
  let u:=rightDirection X (fieldScale X)
  let v:=leftDirection Y (fieldScale Y)
  have hH : 0<h := lt_min hr (by positivity)
  have hG : 0<G0 := by dsimp only [G0,paperG0];positivity
  obtain ⟨hSigma,hBudget,hHOne⟩:=update_scale_geometry delta radius hn1 hL hd hu hr
  have hU : ‖(toLp 2 u : EuclideanSpace ℂ (Fin n))‖ ≤ 1 := right_norm_le_one hn1 X
  have hV : ‖(toLp 2 v : EuclideanSpace ℂ (Fin n))‖ ≤ 1 := left_norm_le_one hn1 Y
  have hUpdate : ‖(sigma:ℂ) • outerProduct u v‖ ≤ sigma := scaled_outer_norm sigma hSigma.le u v hU hV
  have hError:=seed_update_error A B ((sigma:ℂ) • outerProduct u v) delta sigma hd hSeed hUpdate hBudget
  have hNorm:=seed_update_norm A B ((sigma:ℂ) • outerProduct u v) delta sigma hd hu hA hSeed hUpdate hBudget
  have hSeedNorm : ‖B‖ ≤ 2 := by
    have hTriangle : ‖B‖ ≤ ‖B-A‖+‖A‖ := by
      calc
        _=‖(B-A)+A‖ := by congr 1;abel
        _ ≤ _ := norm_add_le _ _
    nlinarith only [hTriangle,hA,hSeed,hu]
  have hSeedDiscr : 16*G0 ≤ ‖B.charpoly.discr‖ :=
    paper_G0_lower hn1 B X Y values hYX hB delta hd hDifference
  have hSeedG : G0 ≤ ‖B.charpoly.discr‖ := by linarith only [hSeedDiscr,hG]
  have hRetention:=starter_discriminant_retention hn B u v hSeedNorm hU hV h G0 hH hHOne hG hSeedG
  have hLower : 8*G0 ≤ ‖(initialMatrix B X Y L delta radius).charpoly.discr‖ :=
    retention_preserves_G0 n hn G0 _ _ hG hSeedDiscr hRetention
  have hLowerG : G0 ≤ ‖(initialMatrix B X Y L delta radius).charpoly.discr‖ := by
    linarith only [hG,hLower]
  exact ⟨hError,hNorm,hLower,separable_of_discr_lower hn1 _ G0 hG hLowerG⟩

end NLARootOldPoleInitialGeometry
end
