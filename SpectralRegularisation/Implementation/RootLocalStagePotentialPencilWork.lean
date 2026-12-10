module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialDataWork

@[expose] public section

/-! Attributed reuse of the accepted actual collision/Jensen proofs. The
terminal estimate retains the integer zero-count improvement: one strict
mark forces at least one whole discriminant zero, rather than half a zero. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLocalStagePotential
open DeterministicSpectralRegularisation Polynomial Complex Metric Real
  NLADegreeOneStationaryCount NLAMarkedIndexPartition NLAPolynomialDiskCount
open scoped BigOperators Matrix.Norms.L2Operator

theorem pencil_simple (p : Parameters) (D : SimpleMatrixPencil p.n) : D.B.charpoly.Separable :=
  (charpoly_separable_iff_injective D.B D.X D.W D.eigenvals D.hWX D.hB).mpr D.hSimple

theorem pencil_nonzero_at_zero (p : Parameters) (D : SimpleMatrixPencil p.n) :
    (pencilDiscriminantPolynomial D.B D.u D.v).eval 0≠0 :=
  pencilDiscriminantPolynomial_zero_ne_zero (by have:=p.order;omega)
    D.B (pencil_simple p D) D.u D.v

theorem source_circle_ascent (p : Parameters) (D : SimpleMatrixPencil p.n) :
    ((1/2:ℝ)*∑ i,NLAJensenLayerCake.logTwoPlus
      (p.radius*‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖/
        (8*NLASpectralBounds.nearestGap D.eigenvals i)))*Real.log 2 ≤
      circleAverage (fun t=>Real.log ‖(pencilDiscriminantPolynomial D.B D.u D.v).eval t‖)
        0 p.radius-Real.log ‖D.B.charpoly.discr‖ := by
  let g := pencilDiscriminantPolynomial D.B D.u D.v
  have ha := (NLASourceCollision.rank_one_discriminant_ascent p.order D p.radius p.radius_positive).1
  have hg0 := pencil_nonzero_at_zero p D
  have hg : AnalyticOnNhd ℂ (fun t=>g.eval t) (closedBall 0 |p.radius|) := by
    intro t ht
    exact (AnalyticOnNhd.eval_polynomial g) t (Set.mem_univ t)
  have heq := NLAJensenMaximum.angularMean_log_norm_ratio_base_two
    (fun t=>g.eval t) 0 p.radius p.radius_positive hg hg0
  rw [heq] at ha
  have hl2 : (0:ℝ)<Real.log 2 := Real.log_pos (by norm_num)
  have h := (le_div_iff₀ hl2).mp ha
  dsimp only [g] at h
  rw [pencilDiscriminantPolynomial_eval_zero (by have:=p.order;omega : 1≤p.n)] at h
  exact h

theorem terminal_circle_mean (p : Parameters) (D : SimpleMatrixPencil p.n) (i : Fin p.n)
    (hMarked : 4*NLASpectralBounds.nearestGap D.eigenvals i <
      (p.radius/16)*‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖) :
    3*Real.log (2:ℝ)≤circleAverage
      (fun t=>Real.log ‖(pencilDiscriminantPolynomial D.B D.u D.v).eval t‖)
        0 p.radius-Real.log ‖D.B.charpoly.discr‖ := by
  classical
  let g := pencilDiscriminantPolynomial D.B D.u D.v
  have hg0 := pencil_nonzero_at_zero p D
  change g.eval 0≠0 at hg0
  have hg : g≠0 := by intro h;apply hg0;rw [h];simp
  letI : Fintype (markedIndices D (p.radius/16)) := Fintype.ofFinite _
  have hCard : 0<Nat.card (markedIndices D (p.radius/16)) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨i,hMarked⟩⟩
  have hCount := NLASourceCollision.rank_one_collision_count p.order D (p.radius/16)
    (div_pos p.radius_positive (by norm_num))
  change Nat.card (markedIndices D (p.radius/16))≤2*closedRootCount g (2*(p.radius/16)) at hCount
  rw [show 2*(p.radius/16)=p.radius/8 by ring] at hCount
  have hInt : 1≤closedRootCount g (p.radius/8) := by omega
  have hz : (1:ℝ)≤NLAJensenBounds.zeroMultiplicitySum (fun t=>g.eval t) 0 (p.radius/8) := by
    unfold NLAJensenBounds.zeroMultiplicitySum
    rw [abs_of_pos (div_pos p.radius_positive (by norm_num)),
      NLAPolynomialDivisorCount.sum_divisor_eq_closedRootCount g hg]
    exact_mod_cast hInt
  have hAnalytic : AnalyticOnNhd ℂ (fun t=>g.eval t) (closedBall 0 |p.radius|) := by
    intro t ht
    exact (AnalyticOnNhd.eval_polynomial g) t (Set.mem_univ t)
  have h := NLAJensenBounds.count_lower_bound_implies_meanGrowth (fun t=>g.eval t)
    0 (p.radius/8) p.radius 1 (div_pos p.radius_positive (by norm_num))
      (by nlinarith [p.radius_positive]) hAnalytic hg0 hz
  have hratio : p.radius/(p.radius/8)=8 := by field_simp [ne_of_gt p.radius_positive]
  have hlog : Real.log (8:ℝ)=3*Real.log (2:ℝ) := by
    rw [show (8:ℝ)=(2:ℝ)^3 by norm_num,Real.log_pow]
    norm_num
  unfold NLAJensenBounds.logarithmicMeanGrowth at h
  dsimp only [g] at h
  rw [pencilDiscriminantPolynomial_eval_zero (by have:=p.order;omega : 1≤p.n)] at h
  simpa only [one_mul,hratio,hlog] using h

end NLARootLocalStagePotential
end
