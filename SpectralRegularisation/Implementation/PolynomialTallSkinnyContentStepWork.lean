module

public import SpectralRegularisation.Implementation.PolynomialTallSkinnyContentWork

@[expose] public section

noncomputable section
namespace NLAPolynomialTallSkinnyContentStep
open NLAPolynomialTallSkinnyData NLAPolynomialTallSkinnyAlgebra
open NLAPolynomialTallSkinnyContent NLAPolynomialTallSkinnyInputReference
open NLAPolynomialTallSkinnyBodySemantic

theorem content_step (L : Layout) (initial before memory : ℕ → ℝ) (outer inner : ℕ)
    (hContent : Content L initial before outer inner)
    (hInputs : InputsEqual L initial before)
    (hStep : StepUpdated L before memory outer inner)
    (hBefore : outputEnd L ≤ L.arena)
    (hFrame : ∀ z,
      (z < NLAPolynomialProductTilePhysicalFrame.writeStart (productLayout L outer) ∨
        NLAPolynomialProductTilePhysicalFrame.writeEnd (productLayout L outer) ≤ z) →
      z < L.arena → memory z=before z) : Content L initial memory outer (inner+1) := by
  intro row hr col hc k hk
  by_cases hLower : outer*L.order ≤ row
  · by_cases hUpper : row < (outer+1)*L.order
    · obtain ⟨hPosition,hLocal⟩:=active_row_bounds L outer row hr hLower hUpper
      have hUpdated:=hStep (row-outer*L.order) hLocal col hc k hk
      rw [hPosition] at hUpdated
      have hContrib:=contribution_equal L initial before hInputs outer inner
        (row-outer*L.order) col (by simpa only [hPosition] using hr) hc
      rw [hContrib,hContent row hr col hc k hk] at hUpdated
      rw [expected_succ_active L initial outer inner row col hLower hUpper,Polynomial.coeff_add]
      exact hUpdated
    · have hOutside : (outer+1)*L.order ≤ row := by omega
      have hCopied:=(NLAPolynomialTileAccumulateData.copiedRows_bounds
        (NLAPolynomialProductTileData.accumulateLayout (productLayout L outer))).1
      have hRowOutside : row < outer*L.order ∨
          outer*L.order+NLAPolynomialTileAccumulateData.copiedRows
            (NLAPolynomialProductTileData.accumulateLayout (productLayout L outer)) ≤ row := by
        right
        have hUpper' : outer*L.order+L.order ≤ row := by simpa [Nat.add_mul] using hOutside
        change NLAPolynomialTileAccumulateData.copiedRows
          (NLAPolynomialProductTileData.accumulateLayout (productLayout L outer)) ≤ L.order at hCopied
        omega
      have hUnchanged:=NLAPolynomialTileRowGeometry.coefficient_outside_written
        (NLAPolynomialProductTileData.accumulateLayout (productLayout L outer)) before memory
        L.arena row col k hr hc hk hBefore hRowOutside (by
          intro z hz hzt
          exact hFrame z hz hzt)
      rw [expected_succ_outside L initial outer inner row col (Or.inr hOutside)]
      exact hUnchanged.trans (hContent row hr col hc k hk)
  · have hOutside : row < outer*L.order := by omega
    have hUnchanged:=NLAPolynomialTileRowGeometry.coefficient_outside_written
      (NLAPolynomialProductTileData.accumulateLayout (productLayout L outer)) before memory
      L.arena row col k hr hc hk hBefore (Or.inl hOutside) (by
        intro z hz hzt
        exact hFrame z hz hzt)
    rw [expected_succ_outside L initial outer inner row col (Or.inl hOutside)]
    exact hUnchanged.trans (hContent row hr col hc k hk)

end NLAPolynomialTallSkinnyContentStep

