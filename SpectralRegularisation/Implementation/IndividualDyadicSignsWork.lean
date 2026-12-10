module

public import SpectralRegularisation.Implementation.IndividualDyadicSignFormsWork

@[expose] public section

/-! Paper-fidelity exact dyadic sign directions. The unchanged accepted
scaledTwoPassProgram(true) produces the least dyadic scale; its successful
coordinates imply overlap at least ||P_i||/(64*n), retaining W/25 weight. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualDyadicSigns
open DeterministicSpectralRegularisation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem computed_coordinate_bounds {n : ℕ} (hn : 1 ≤ n) (X Y : CMatrix n)
    (weights : Fin n → ℝ) (memory : ℕ → ℝ) (k : ℕ)
    (h : ComputedSignDirections true weights (fun j i=>Y i j) (fun j i=>X j i) memory k)
    (i : Fin n) (hGood : exactStoredGood X Y memory i) :
    Real.sqrt (∑ j : Fin n,Complex.normSq (Y i j))/(4*(2^k:ℝ)) ≤
      ‖∑ j : Fin n,Y i j*storedOutputDirection n memory (scaledOutputBase n n) j‖ ∧
    Real.sqrt (∑ j : Fin n,Complex.normSq (X j i))/(4*(2^k:ℝ)) ≤
      ‖∑ j : Fin n,storedOutputDirection n memory (scaledOutputBase n n+n) j*X j i‖ := by
  let D:=scalingDenominator true n k
  have hD : (0:ℝ) < (D:ℝ) := by exact_mod_cast scalingDenominator_positive true n k hn
  have hDen : 2*(D:ℝ)=4*(2^k:ℝ) := by simp only [D,scalingDenominator,↓reduceIte,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat];ring
  have hL := sqrt_energy_scaled_lower
    (∑ j : Fin n,Complex.normSq (Y i j)) (D:ℝ)
    (∑ j : Fin n,(memory (twoPassLeftBase n n+j.val):ℂ)*Y i j)
    (Finset.sum_nonneg (fun _ _=>Complex.normSq_nonneg _)) hD hGood.1
  have hR := sqrt_energy_scaled_lower
    (∑ j : Fin n,Complex.normSq (X j i)) (D:ℝ)
    (∑ j : Fin n,(memory (outerSignBase n n+j.val):ℂ)*X j i)
    (Finset.sum_nonneg (fun _ _=>Complex.normSq_nonneg _)) hD hGood.2
  simp only [Complex.ofReal_natCast,hDen] at hL hR
  rw [←stored_left_form n D Y memory h.scaled i] at hL
  rw [←stored_right_form n D X memory h.scaled i] at hR
  exact ⟨hL,hR⟩

theorem computed_exact_projector_overlap {n : ℕ} (hn : 1 ≤ n) (X Y : CMatrix n)
    (weights : Fin n → ℝ) (memory : ℕ → ℝ) (k : ℕ)
    (h : ComputedSignDirections true weights (fun j i=>Y i j) (fun j i=>X j i) memory k)
    (i : Fin n) (hGood : exactStoredGood X Y memory i) :
    ‖basisProjector X Y i‖/(64*(n:ℝ)) ≤
      ‖projectorOverlap (basisProjector X Y i)
        (storedOutputDirection n memory (scaledOutputBase n n))
        (storedOutputDirection n memory (scaledOutputBase n n+n))‖ := by
  let EL:=∑ j : Fin n,Complex.normSq (Y i j)
  let ER:=∑ j : Fin n,Complex.normSq (X j i)
  have hEL : 0 ≤ EL := Finset.sum_nonneg (fun _ _=>Complex.normSq_nonneg _)
  have hER : 0 ≤ ER := Finset.sum_nonneg (fun _ _=>Complex.normSq_nonneg _)
  have hPN : Real.sqrt EL*Real.sqrt ER=‖basisProjector X Y i‖ := by
    rw [←Real.sqrt_mul hEL]
    have hSquare : EL*ER=‖basisProjector X Y i‖^2 := by
      simp only [EL,ER,basisProjector_square_norm,Complex.normSq_eq_norm_sq]
      ring
    rw [hSquare,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hCoordinates:=computed_coordinate_bounds hn X Y weights memory k h i hGood
  have hMul:=mul_le_mul hCoordinates.2 hCoordinates.1 (by positivity) (by positivity)
  have hStar (j : Fin n) : star (storedOutputDirection n memory (scaledOutputBase n n+n) j)=
      storedOutputDirection n memory (scaledOutputBase n n+n) j := by
    change star (memory (scaledOutputBase n n+n+j.val):ℂ)=(memory (scaledOutputBase n n+n+j.val):ℂ)
    simp
  have hFactor : projectorOverlap (basisProjector X Y i)
      (storedOutputDirection n memory (scaledOutputBase n n))
      (storedOutputDirection n memory (scaledOutputBase n n+n))=
      (∑ j : Fin n,storedOutputDirection n memory (scaledOutputBase n n+n) j*X j i)*
      (∑ j : Fin n,Y i j*storedOutputDirection n memory (scaledOutputBase n n) j) := by
    rw [basisProjector_overlap_factor]
    simp only [hStar]
  have hPositive : (0:ℝ) < (2:ℝ)^k := by positivity
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hScale : ((2:ℝ)^k)^2 ≤ 4*(n:ℝ) := by
    exact_mod_cast (dyadic_square_lt_four_count n k hn h.witness).le
  calc
    _≤‖basisProjector X Y i‖/(16*((2:ℝ)^k)^2) := by
      apply (div_le_div_iff₀ (by positivity : (0:ℝ)<64*(n:ℝ)) (by positivity)).2
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hScale]) (norm_nonneg _)
    _=(Real.sqrt ER/(4*(2:ℝ)^k))*(Real.sqrt EL/(4*(2:ℝ)^k)) := by rw [←hPN];ring
    _≤_ := by rw [hFactor,norm_mul];exact hMul

theorem computational_exact_dyadic_sign_directions {n : ℕ} (hn : 1 ≤ n)
    (X Y : CMatrix n) (hYX : Y*X=1) (weights : Fin n → ℝ)
    (hWeights : ∀ i,0 ≤ weights i) (s : MachineState) (hpc : s.pc=0)
    (hInput : EncodedSignInputs weights (fun j i=>Y i j) (fun j i=>X j i) s) :
    ∃ (k ticks : ℕ) (final : MachineState),
      execute (scaledTwoPassProgram true) ticks s=some final ∧
      Halted (scaledTwoPassProgram true) final ∧
      ComputedSignDirections true weights (fun j i=>Y i j) (fun j i=>X j i) final.memory k ∧
      (2^k)^2 < 4*n ∧
      ‖storedOutputDirection n final.memory (scaledOutputBase n n)‖ ≤ 1/2 ∧
      ‖storedOutputDirection n final.memory (scaledOutputBase n n+n)‖ ≤ 1/2 ∧
      ((∑ i,weights i)/25 ≤ ∑ i,if ‖basisProjector X Y i‖/(64*(n:ℝ)) ≤
        ‖projectorOverlap (basisProjector X Y i)
          (storedOutputDirection n final.memory (scaledOutputBase n n))
          (storedOutputDirection n final.memory (scaledOutputBase n n+n))‖ then weights i else 0) ∧
      ticks ≤ 1700*n^2 := by
  obtain ⟨k,ticks,final,he,hh,h,ht⟩:=computationalSignDirections_execute true weights
    (fun j i=>Y i j) (fun j i=>X j i) s hn le_rfl hpc hInput hWeights
    (fun i=>by simpa [signEnergy,leftSignCoefficients,List.sum_ofFn] using (basis_sign_energies_pos X Y hYX i).1)
    (fun i=>by simpa [signEnergy,rightSignCoefficients,List.sum_ofFn] using (basis_sign_energies_pos X Y hYX i).2)
  refine ⟨k,ticks,final,he,hh,h,dyadic_square_lt_four_count n k hn h.witness,h.normLeft,h.normRight,?_,ht⟩
  refine h.retained.trans (Finset.sum_le_sum (fun i _=>?_))
  by_cases hGood : exactStoredGood X Y final.memory i
  · have hOverlap:=computed_exact_projector_overlap hn X Y weights final.memory k h i hGood
    simp only [exactStoredGood] at hGood
    simp [hGood,hOverlap]
  · simp only [exactStoredGood] at hGood
    simp only [ite_eq_right hGood]
    split_ifs <;> first | exact hWeights i | exact le_rfl

end NLAIndividualDyadicSigns
end
