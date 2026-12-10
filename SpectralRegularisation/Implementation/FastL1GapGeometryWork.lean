module

public import SpectralRegularisation.Implementation.FastL1GapMathWork
public import SpectralRegularisation.Implementation.FastL1GeometryWork

@[expose] public section

/-! Exact nearest-l1/nearest-Euclidean squared comparison and the
paper's two-node perturbation factor, for every original label. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1Nearest
open NLAPolynomialDegree NLAFastL1Geometry

theorem squared_gap_comparison (n : ℕ) (hn : 2 ≤ n) (memory : ℕ → ℝ)
    (nodes i : ℕ) (hi : i<n) :
    NLAIndividualReferenceSelector.gapSq n memory nodes i ≤ (gap n memory nodes i)^2 ∧
      (gap n memory nodes i)^2 ≤ 2*NLAIndividualReferenceSelector.gapSq n memory nodes i := by
  have hL:=gap_attained n hn memory nodes i hi
  have hE:=NLAIndividualReferenceSelectorGapMath.gapSq_attained n hn memory nodes i hi
  constructor
  · obtain ⟨j,hj,hne,hGap⟩:=hL.2.1
    calc
      NLAIndividualReferenceSelector.gapSq n memory nodes i ≤
          NLAIndividualReferenceSelector.distanceSq memory nodes i j:=hE.2.2 j hj hne
      _ ≤ (distance memory nodes i j)^2:=by
        simpa only [NLAIndividualReferenceSelector.distanceSq,distance_eq_l1] using
          normSq_le_l1_sq (readComplex memory nodes i-readComplex memory nodes j)
      _ = (gap n memory nodes i)^2:=by rw [hGap]
  · obtain ⟨j,hj,hne,hGap⟩:=hE.2.1
    have hMin:=hL.2.2 j hj hne
    have hProduct:=mul_nonneg (sub_nonneg.mpr hMin)
      (add_nonneg (distance_nonnegative memory nodes i j) hL.1)
    have hSquare : (gap n memory nodes i)^2 ≤ (distance memory nodes i j)^2:=by
      nlinarith only [hProduct]
    calc
      (gap n memory nodes i)^2 ≤ (distance memory nodes i j)^2:=hSquare
      _ ≤ 2*NLAIndividualReferenceSelector.distanceSq memory nodes i j:=by
        simpa only [NLAIndividualReferenceSelector.distanceSq,distance_eq_l1] using
          l1_sq_le_two_normSq (readComplex memory nodes i-readComplex memory nodes j)
      _ = 2*NLAIndividualReferenceSelector.gapSq n memory nodes i:=by rw [hGap]

theorem gap_perturbation (n : ℕ) (hn : 2 ≤ n) (old new : ℕ → ℝ)
    (oldNodes newNodes : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hMove : ∀ j,j<n → ‖readComplex old oldNodes j-readComplex new newNodes j‖ ≤ e)
    (i : ℕ) (hi : i<n) :
    |gap n old oldNodes i-gap n new newNodes i| ≤ 2*Real.sqrt 2*e := by
  have hOld:=gap_attained n hn old oldNodes i hi
  have hNew:=gap_attained n hn new newNodes i hi
  have hPair (j : ℕ) (hj : j<n) :
      |distance old oldNodes i j-distance new newNodes i j| ≤ 2*Real.sqrt 2*e := by
    exact pair_perturbation (readComplex old oldNodes i) (readComplex old oldNodes j)
      (readComplex new newNodes i) (readComplex new newNodes j) e (hMove i hi) (hMove j hj)
  obtain ⟨jOld,hjOld,hneOld,hOldValue⟩:=hOld.2.1
  obtain ⟨jNew,hjNew,hneNew,hNewValue⟩:=hNew.2.1
  have hPairOld:=abs_le.mp (hPair jOld hjOld)
  have hPairNew:=abs_le.mp (hPair jNew hjNew)
  have hMinOld:=hOld.2.2 jNew hjNew hneNew
  have hMinNew:=hNew.2.2 jOld hjOld hneOld
  rw [hOldValue] at hMinOld ⊢
  rw [hNewValue] at hMinNew ⊢
  exact abs_le.mpr ⟨by linarith only [hPairOld.1,hMinNew],by linarith only [hPairNew.2,hMinOld]⟩

end NLAFastL1Nearest
end
