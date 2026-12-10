module

public import SpectralRegularisation.Implementation.IndividualCoordinateGeometryWork
public import SpectralRegularisation.Implementation.IndividualDyadicSignsWork

@[expose] public section

/-! The exact Frobenius threshold preserves every successful dyadic
coordinate, hence the original projector overlap and retained weight. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualCoordinateAdjustment
open DeterministicSpectralRegularisation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem projector_sqrt_norm {n : ℕ} (X Y : CMatrix n) (i : Fin n) :
    ‖basisProjector X Y i‖=
      Real.sqrt (∑ j : Fin n,Complex.normSq (Y i j))*Real.sqrt (∑ j : Fin n,Complex.normSq (X j i)) := by
  symm
  rw [←Real.sqrt_mul (Finset.sum_nonneg (fun _ _=>Complex.normSq_nonneg _))]
  have hSquare : (∑ j : Fin n,Complex.normSq (Y i j))*(∑ j : Fin n,Complex.normSq (X j i))=
      ‖basisProjector X Y i‖^2 := by
    simp only [basisProjector_square_norm,Complex.normSq_eq_norm_sq]
    ring
  rw [hSquare,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem coordinate_energies_le_frobenius {n : ℕ} (X Y : CMatrix n) (i : Fin n) :
    (∑ j : Fin n,Complex.normSq (Y i j)) ≤ frobeniusSquared Y ∧
      (∑ j : Fin n,Complex.normSq (X j i)) ≤ frobeniusSquared X := by
  constructor
  · simpa only [Complex.normSq_eq_norm_sq,frobeniusSquared] using
      (Finset.single_le_sum (fun j _=>Finset.sum_nonneg (fun k _=>sq_nonneg ‖Y j k‖)) (Finset.mem_univ i))
  · simp only [Complex.normSq_eq_norm_sq,frobeniusSquared]
    rw [Finset.sum_comm]
    exact Finset.single_le_sum (fun j _=>Finset.sum_nonneg (fun k _=>sq_nonneg ‖X k j‖)) (Finset.mem_univ i)

theorem threshold_coordinate_margins {n : ℕ} (hn : 1 ≤ n) (X Y : CMatrix n) (hYX : Y*X=1)
    (s : ℝ) (hs : 0 < s) (hScale : s ≤ 2*(n:ℝ)) (i : Fin n) :
    threshold X Y ≤ Real.sqrt (∑ j : Fin n,Complex.normSq (Y i j))/(4*s) ∧
      threshold X Y ≤ Real.sqrt (∑ j : Fin n,Complex.normSq (X j i))/(4*s) := by
  let total:=1+frobeniusSquared X+frobeniusSquared Y
  have hX:=frobeniusSquared_nonneg X
  have hY:=frobeniusSquared_nonneg Y
  have hTotal : 0 < total := by dsimp only [total];positivity
  have hProjector:=one_le_basisProjector_norm X Y hYX i
  rw [projector_sqrt_norm] at hProjector
  have hE:=coordinate_energies_le_frobenius X Y i
  have hRootRow:=Real.sqrt_le_sqrt hE.1
  have hRootCol:=Real.sqrt_le_sqrt hE.2
  have hFX : Real.sqrt (frobeniusSquared X) ≤ total := by
    dsimp only [total]
    nlinarith only [sq_nonneg (Real.sqrt (frobeniusSquared X)-1),
      Real.sq_sqrt hX,Real.sqrt_nonneg (frobeniusSquared X),hY]
  have hFY : Real.sqrt (frobeniusSquared Y) ≤ total := by
    dsimp only [total]
    nlinarith only [sq_nonneg (Real.sqrt (frobeniusSquared Y)-1),
      Real.sq_sqrt hY,Real.sqrt_nonneg (frobeniusSquared Y),hX]
  have hRow : 1 ≤ Real.sqrt (∑ j : Fin n,Complex.normSq (Y i j))*total :=
    hProjector.trans (mul_le_mul_of_nonneg_left (hRootCol.trans hFX) (Real.sqrt_nonneg _))
  have hCol : 1 ≤ Real.sqrt (∑ j : Fin n,Complex.normSq (X j i))*total := by
    rw [mul_comm] at hProjector
    exact hProjector.trans (mul_le_mul_of_nonneg_left (hRootRow.trans hFY) (Real.sqrt_nonneg _))
  have hnR : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : (0:ℝ) < (n:ℝ) := by linarith only [hnR]
  have hn3 : (n:ℝ) ≤ (n:ℝ)^3 := by simpa only [pow_one] using pow_le_pow_right₀ hnR (show 1≤3 by decide)
  have hCount : 4*s ≤ 100*(n:ℝ)^3 := by nlinarith only [hScale,hnR,hn3]
  have hSmall : threshold X Y*(4*s) ≤ 1/total := by
    calc
      _=(4*s/(100*(n:ℝ)^3))/total := by
        dsimp only [threshold,total]
        field_simp [ne_of_gt hn0,ne_of_gt hTotal] <;> ring
      _≤1/total := div_le_div_of_nonneg_right ((div_le_one (by positivity)).2 hCount) hTotal.le
  constructor
  · apply (le_div_iff₀ (by positivity : (0:ℝ)<4*s)).2
    exact hSmall.trans ((div_le_iff₀ hTotal).2 hRow)
  · apply (le_div_iff₀ (by positivity : (0:ℝ)<4*s)).2
    exact hSmall.trans ((div_le_iff₀ hTotal).2 hCol)

theorem row_overlap_factor {n : ℕ} (X Y : CMatrix n) (i : Fin n) (u v : Fin n → ℂ) :
    rowOverlap (basisProjector X Y i) u v=Matrix.vecMul v X i*Y.mulVec u i := by
  have hEq : rowOverlap (basisProjector X Y i) u v=
      projectorOverlap (basisProjector X Y i) u (fun j=>star (v j)) := by
    simp only [rowOverlap,projectorOverlap,star_star]
  rw [hEq,basisProjector_overlap_factor]
  simp only [star_star,Matrix.vecMul,Matrix.mulVec,dotProduct]

theorem successful_coordinates_unchanged {n : ℕ} (hn : 1 ≤ n) (X Y : CMatrix n)
    (hXY : X*Y=1) (hYX : Y*X=1) (u v : Fin n → ℂ)
    (s : ℝ) (hs : 0 < s) (hScale : s ≤ 2*(n:ℝ)) (i : Fin n)
    (hLeft : Real.sqrt (∑ j : Fin n,Complex.normSq (Y i j))/(4*s) ≤ ‖Y.mulVec u i‖)
    (hRight : Real.sqrt (∑ j : Fin n,Complex.normSq (X j i))/(4*s) ≤ ‖Matrix.vecMul v X i‖) :
    Y.mulVec (adjustedColumn X Y u) i=Y.mulVec u i ∧
      Matrix.vecMul (adjustedRow X Y v) X i=Matrix.vecMul v X i ∧
      rowOverlap (basisProjector X Y i) (adjustedColumn X Y u) (adjustedRow X Y v)=
        rowOverlap (basisProjector X Y i) u v := by
  have hMargins:=threshold_coordinate_margins hn X Y hYX s hs hScale i
  have hRef:=adjusted_reference_coordinates X Y hXY hYX u v
  have hLeftEq : Y.mulVec (adjustedColumn X Y u) i=Y.mulVec u i := by
    rw [hRef.1]
    exact (coordinateFloor_properties _ (threshold_positive hn X Y) _).2.2.2 (hMargins.1.trans hLeft)
  have hRightEq : Matrix.vecMul (adjustedRow X Y v) X i=Matrix.vecMul v X i := by
    rw [hRef.2]
    exact (coordinateFloor_properties _ (threshold_positive hn X Y) _).2.2.2 (hMargins.2.trans hRight)
  refine ⟨hLeftEq,hRightEq,?_⟩
  rw [row_overlap_factor,row_overlap_factor,hLeftEq,hRightEq]

theorem adjusted_dyadic_mass {n : ℕ} (hn : 1 ≤ n) (X Y : CMatrix n)
    (hXY : X*Y=1) (hYX : Y*X=1) (weights : Fin n → ℝ) (hWeights : ∀ i,0 ≤ weights i)
    (memory : ℕ → ℝ) (k : ℕ)
    (h : ComputedSignDirections true weights (fun j i=>Y i j) (fun j i=>X j i) memory k) :
    let u : Fin n → ℂ:=storedOutputDirection n memory (scaledOutputBase n n)
    let v : Fin n → ℂ:=storedOutputDirection n memory (scaledOutputBase n n+n)
    (∑ i,weights i)/25 ≤ ∑ i,if ‖basisProjector X Y i‖/(64*(n:ℝ)) ≤
      ‖rowOverlap (basisProjector X Y i) (adjustedColumn X Y u) (adjustedRow X Y v)‖ then weights i else 0 := by
  dsimp only
  have hScale : (2:ℝ)^k ≤ 2*(n:ℝ) := by
    have hh:=h.witness
    simp only [scalingWitness,↓reduceIte] at hh
    exact_mod_cast hh.2.2.2
  refine h.retained.trans (Finset.sum_le_sum (fun i _=>?_))
  by_cases hGood : exactStoredGood X Y memory i
  · have hCoordinates:=NLAIndividualDyadicSigns.computed_coordinate_bounds hn X Y weights memory k h i hGood
    have hPreserve:=successful_coordinates_unchanged hn X Y hXY hYX
      (storedOutputDirection n memory (scaledOutputBase n n))
      (storedOutputDirection n memory (scaledOutputBase n n+n)) ((2:ℝ)^k) (by positivity) hScale i hCoordinates.1 hCoordinates.2
    have hNominal : rowOverlap (basisProjector X Y i)
        (storedOutputDirection n memory (scaledOutputBase n n))
        (storedOutputDirection n memory (scaledOutputBase n n+n))=
        projectorOverlap (basisProjector X Y i)
          (storedOutputDirection n memory (scaledOutputBase n n))
          (storedOutputDirection n memory (scaledOutputBase n n+n)) := by
      have hStar (j : Fin n) : star (storedOutputDirection n memory (scaledOutputBase n n+n) j)=
          storedOutputDirection n memory (scaledOutputBase n n+n) j := by
        change star (memory (scaledOutputBase n n+n+j.val):ℂ)=(memory (scaledOutputBase n n+n+j.val):ℂ)
        simp
      simp only [rowOverlap,projectorOverlap,hStar]
    have hOverlap:=NLAIndividualDyadicSigns.computed_exact_projector_overlap hn X Y weights memory k h i hGood
    rw [←hNominal,←hPreserve.2.2] at hOverlap
    simp only [exactStoredGood] at hGood
    simp [hGood,hOverlap]
  · simp only [exactStoredGood] at hGood
    simp only [ite_eq_right hGood]
    split_ifs <;> first | exact hWeights i | exact le_rfl

end NLAIndividualCoordinateAdjustment
end
