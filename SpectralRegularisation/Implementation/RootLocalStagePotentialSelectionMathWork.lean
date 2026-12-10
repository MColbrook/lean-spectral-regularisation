module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialPencilWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialLogNumericsWork

@[expose] public section

/-! Exact finite inequalities from the original selector windows and sign
overlap mass. The mass/window premises are explicit intermediate facts to
be produced by the already executed selector/direction routines, never a
gain or termination assumption of Main. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLocalStagePotential
open DeterministicSpectralRegularisation Polynomial Complex Metric Real
  NLADegreeOneStationaryCount NLAJensenLayerCake
open scoped BigOperators Matrix.Norms.L2Operator

theorem logTwoPlus_nonnegative (x : ℝ) : 0≤logTwoPlus x := by
  exact div_nonneg (logPlus_nonneg x) (le_of_lt (Real.log_pos (by norm_num : (1:ℝ)<2)))

theorem logTwoPlus_power_lower (x : ℝ) (k : ℕ) (h : (2:ℝ)^k≤x) :
    (k:ℝ)≤logTwoPlus x := by
  have hmax : (2:ℝ)^k≤max 1 x := h.trans (le_max_right _ _)
  have hl := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) k) hmax
  rw [Real.log_pow] at hl
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).2 hl

theorem batch_circle_mean (p : Parameters) (D : SimpleMatrixPencil p.n)
    (successful : Finset (Fin p.n))
    (hMass : (paperM p.n p.depth:ℝ)/25≤(successful.card:ℝ))
    (hMarked : ∀ i∈successful,4*NLASpectralBounds.nearestGap D.eigenvals i <
      (p.radius/16)*‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖) :
    (3/50:ℝ)*(paperM p.n p.depth:ℝ)*Real.log 2≤
      circleAverage (fun t=>Real.log ‖(pencilDiscriminantPolynomial D.B D.u D.v).eval t‖)
        0 p.radius-Real.log ‖D.B.charpoly.discr‖ := by
  classical
  let f := fun i=>logTwoPlus (p.radius*‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖/
    (8*NLASpectralBounds.nearestGap D.eigenvals i))
  have hEach (i : Fin p.n) (hi : i∈successful) : (3:ℝ)≤f i := by
    have hs := (NLASpectralBounds.nearestGap_positive_attained_minimum D.eigenvals D.hSimple i
      (NLASpectralBounds.fin_has_other_index p.order i)).1
    apply logTwoPlus_power_lower _ 3
    norm_num
    apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<8) hs)).2
    have hm := hMarked i hi
    nlinarith
  have hSum : (3:ℝ)*(successful.card:ℝ)≤∑ i,f i := by
    calc
      _ = ∑ i∈successful,(3:ℝ) := by simp [mul_comm]
      _ ≤ ∑ i∈successful,f i := Finset.sum_le_sum (fun i hi=>hEach i hi)
      _ ≤ ∑ i,f i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _=>logTwoPlus_nonnegative _)
  have hSource := source_circle_ascent p D
  have hLog : (0:ℝ)<Real.log 2 := Real.log_pos (by norm_num)
  have hSum' : (3/25:ℝ)*(paperM p.n p.depth:ℝ)≤∑ i,f i := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hSum' (le_of_lt hLog)
  change (1/2:ℝ)*(∑ i,f i)*Real.log 2≤_ at hSource
  nlinarith

theorem individual_circle_mean (p : Parameters) (D : SimpleMatrixPencil p.n)
    (gamma : Fin p.n → ℕ)
    (hMass : (∑ i,(gamma i:ℝ))/25≤∑ i,if ‖basisProjector D.X D.W i‖/(64*(p.n:ℝ))≤
      ‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖ then (gamma i:ℝ) else 0)
    (hWindow : ∀ i,0<gamma i → (2:ℝ)^(gamma i)≤p.radius*‖basisProjector D.X D.W i‖/
      ((2:ℝ)^16*(p.n:ℝ)*NLASpectralBounds.nearestGap D.eigenvals i)) :
    ((∑ i,(gamma i:ℝ))/50)*Real.log 2≤
      circleAverage (fun t=>Real.log ‖(pencilDiscriminantPolynomial D.B D.u D.v).eval t‖)
        0 p.radius-Real.log ‖D.B.charpoly.discr‖ := by
  classical
  let f := fun i=>logTwoPlus (p.radius*‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖/
    (8*NLASpectralBounds.nearestGap D.eigenvals i))
  have hn : (0:ℝ)<p.n := by exact_mod_cast (by have:=p.order;omega : 0<p.n)
  have hr := p.radius_positive
  have hEach (i : Fin p.n) :
      (if ‖basisProjector D.X D.W i‖/(64*(p.n:ℝ))≤
        ‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖ then (gamma i:ℝ) else 0)≤f i := by
    by_cases hi : ‖basisProjector D.X D.W i‖/(64*(p.n:ℝ))≤
      ‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖
    · rw [if_pos hi]
      by_cases hzero : gamma i=0
      · simpa only [hzero,Nat.cast_zero] using logTwoPlus_nonnegative
          (p.radius*‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖/
            (8*NLASpectralBounds.nearestGap D.eigenvals i))
      · have hs := (NLASpectralBounds.nearestGap_positive_attained_minimum D.eigenvals D.hSimple i
          (NLASpectralBounds.fin_has_other_index p.order i)).1
        have hw := (le_div_iff₀ (by positivity : (0:ℝ)<(2:ℝ)^16*(p.n:ℝ)*
          NLASpectralBounds.nearestGap D.eigenvals i)).mp (hWindow i (by omega))
        have hc := (div_le_iff₀ (by positivity : (0:ℝ)<64*(p.n:ℝ))).mp hi
        have hcr := mul_le_mul_of_nonneg_left hc (le_of_lt hr)
        have hcomb : (64*(p.n:ℝ))*((2:ℝ)^(gamma i)*(1024*NLASpectralBounds.nearestGap D.eigenvals i))≤
            (64*(p.n:ℝ))*(p.radius*‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖) := by nlinarith
        have hred : (2:ℝ)^(gamma i)*(1024*NLASpectralBounds.nearestGap D.eigenvals i)≤
            p.radius*‖projectorOverlap (basisProjector D.X D.W i) D.u D.v‖ := by
          by_contra h
          have hrev := mul_lt_mul_of_pos_left (lt_of_not_ge h) (by positivity : (0:ℝ)<64*(p.n:ℝ))
          exact (not_lt_of_ge hcomb) hrev
        apply logTwoPlus_power_lower
        apply (le_div_iff₀ (by positivity : (0:ℝ)<8*NLASpectralBounds.nearestGap D.eigenvals i)).2
        nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) (gamma i)) (le_of_lt hs)]
    · rw [if_neg hi]
      exact logTwoPlus_nonnegative _
  have hSum : (∑ i,(gamma i:ℝ))/25≤∑ i,f i :=
    hMass.trans (Finset.sum_le_sum (fun i _=>hEach i))
  have hSource := source_circle_ascent p D
  have hLog : (0:ℝ)<Real.log 2 := Real.log_pos (by norm_num)
  have hm := mul_le_mul_of_nonneg_right hSum (le_of_lt hLog)
  change (1/2:ℝ)*(∑ i,f i)*Real.log 2≤_ at hSource
  nlinarith

end NLARootLocalStagePotential
end
