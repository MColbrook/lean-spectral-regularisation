module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsNominalMathWork

@[expose] public section

/-! Pure paper consequences of the actual computed sign witness and the
actual four-product/floor word meanings. Existing coordinate-math14 and
dyadic-signs7 proofs are attributed and receive zero repeated credit. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsMath
open Matrix DeterministicSpectralRegularisation NLAIndividualCoordinateAdjustment
  NLAIndividualAllocatedDirectionsExecution
open scoped BigOperators Matrix.Norms.L2Operator

structure Certificate (n : ℕ) (X Y : CMatrix n) (weights : Fin n → ℝ)
    (u0 v0 u vrow : Fin n → ℂ) (k : ℕ) : Prop where
  least : n ≤ (2^k)^2
  minimal : ∀ j,j < k → (2^j)^2 < n
  small : (2^k)^2 < 4*n
  entries : ∀ i,
    (u0 i=1/((2*2^k:ℕ):ℂ) ∨ u0 i= -(1/((2*2^k:ℕ):ℂ))) ∧
    (v0 i=1/((2*2^k:ℕ):ℂ) ∨ v0 i= -(1/((2*2^k:ℕ):ℂ)))
  nominal_left : ‖euclidean u0‖ ≤ 1/2
  nominal_right : ‖euclidean v0‖ ≤ 1/2
  left_formula : u=adjustedColumn X Y u0
  right_formula : vrow=adjustedRow X Y v0
  left_displacement : ‖euclidean (u-u0)‖ ≤ 1/(100*(n:ℝ)^2*Real.sqrt (n:ℝ))
  right_displacement : ‖euclidean (vrow-v0)‖ ≤ 1/(100*(n:ℝ)^2*Real.sqrt (n:ℝ))
  norm_left : ‖euclidean u‖ ≤ 1
  norm_right : ‖euclidean vrow‖ ≤ 1
  reference_nonzero : ∀ i,Y.mulVec u i≠0 ∧ Matrix.vecMul vrow X i≠0
  successful_left : ∀ i,threshold X Y ≤ ‖Y.mulVec u0 i‖ → Y.mulVec u i=Y.mulVec u0 i
  successful_right : ∀ i,threshold X Y ≤ ‖Matrix.vecMul v0 X i‖ →
    Matrix.vecMul vrow X i=Matrix.vecMul v0 X i
  mass : (∑ i,weights i)/25 ≤ ∑ i,if ‖basisProjector X Y i‖/(64*(n:ℝ)) ≤
    ‖rowOverlap (basisProjector X Y i) u vrow‖ then weights i else 0

theorem certificate {n : ℕ} (hn : 1 ≤ n) (X Y : CMatrix n)
    (hXY : X*Y=1) (hYX : Y*X=1) (weights : Fin n → ℝ) (hWeights : ∀ i,0 ≤ weights i)
    (memory : ℕ→ℝ) (k : ℕ)
    (hComputed : ComputedSignDirections true weights (fun j i=>Y i j) (fun j i=>X j i) memory k)
    (u0 v0 u vrow : Fin n → ℂ)
    (hU0 : u0=(fun i=>storedOutputDirection n memory (scaledOutputBase n n) i))
    (hV0 : v0=(fun i=>storedOutputDirection n memory (scaledOutputBase n n+n) i))
    (hU : u=adjustedColumn X Y u0) (hV : vrow=adjustedRow X Y v0) :
    Certificate n X Y weights u0 v0 u vrow k := by
  have hWitness:=hComputed.witness
  simp only [scalingWitness,↓reduceIte] at hWitness
  have hLeft : ‖euclidean u0‖ ≤ 1/2 := by
    rw [euclidean_logical _ _ _ _ hU0]
    exact hComputed.normLeft
  have hRight : ‖euclidean v0‖ ≤ 1/2 := by
    rw [euclidean_logical _ _ _ _ hV0]
    exact hComputed.normRight
  have hDelta:=adjusted_displacement hn X Y hXY hYX u0 v0
  have hNorms:=adjusted_norms_and_nonzero hn X Y hXY hYX u0 v0 hLeft hRight
  have hRef:=adjusted_reference_coordinates X Y hXY hYX u0 v0
  refine ⟨hWitness.1,hWitness.2.1,
    NLAIndividualDyadicSigns.dyadic_square_lt_four_count n k hn hComputed.witness,?_,
    hLeft,hRight,hU,hV,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    simpa only [hU0,hV0,scalingDenominator,↓reduceIte] using hComputed.entries i
  · simpa only [hU] using hDelta.1
  · simpa only [hV] using hDelta.2
  · simpa only [hU] using hNorms.1
  · simpa only [hV] using hNorms.2.1
  · intro i
    exact ⟨by simpa only [hU] using hNorms.2.2.1 i,
      by simpa only [hV] using hNorms.2.2.2 i⟩
  · intro i hi
    rw [hU,hRef.1]
    exact (coordinateFloor_properties _ (threshold_positive hn X Y) _).2.2.2 hi
  · intro i hi
    rw [hV,hRef.2]
    exact (coordinateFloor_properties _ (threshold_positive hn X Y) _).2.2.2 hi
  · have hm:=adjusted_dyadic_mass hn X Y hXY hYX weights hWeights memory k hComputed
    dsimp only at hm
    simpa only [hU,hV,hU0,hV0] using hm

end NLAIndividualAllocatedDirectionsMath
end
