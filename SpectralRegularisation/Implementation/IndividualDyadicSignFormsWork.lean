module

public import SpectralRegularisation

@[expose] public section

/-! Attributed bridges from the accepted actual scaled two-pass sign
program. These use its computed least dyadic witness and exact real
output words; they introduce no new sign or execution oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualDyadicSigns
open DeterministicSpectralRegularisation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem dyadic_square_lt_four_count (n k : ℕ) (hn : 1 ≤ n)
    (h : scalingWitness true n k) : (2^k)^2 < 4*n := by
  simp only [scalingWitness,↓reduceIte] at h
  cases k with
  | zero => norm_num;omega
  | succ j =>
    have hj:=h.2.1 j (by omega)
    have hPower : ((2:ℕ)^(j+1))^2=4*(2^j)^2 := by
      rw [show (2:ℕ)^(j+1)=2^j*2 from pow_succ 2 j]
      ring
    rw [hPower]
    omega

theorem stored_left_form (n D : ℕ) (X : CMatrix n) (memory : ℕ → ℝ)
    (h : StoredScaledPair n n D memory) (i : Fin n) :
    (∑ j : Fin n,X i j*storedOutputDirection n memory (scaledOutputBase n n) j)=
      (∑ j : Fin n,(memory (twoPassLeftBase n n+j.val):ℂ)*X i j)/(D:ℂ) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  change X i j*(memory (scaledOutputBase n n+j.val):ℂ)=_
  rw [h.left j.val j.is_lt]
  push_cast
  ring

theorem stored_right_form (n D : ℕ) (X : CMatrix n) (memory : ℕ → ℝ)
    (h : StoredScaledPair n n D memory) (i : Fin n) :
    (∑ j : Fin n,storedOutputDirection n memory (scaledOutputBase n n+n) j*X j i)=
      (∑ j : Fin n,(memory (outerSignBase n n+j.val):ℂ)*X j i)/(D:ℂ) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  change (memory (scaledOutputBase n n+n+j.val):ℂ)*X j i=_
  rw [h.right j.val j.is_lt]
  push_cast
  ring

theorem sqrt_energy_scaled_lower (energy d : ℝ) (z : ℂ)
    (hEnergy : 0 ≤ energy) (hd : 0 < d) (hScore : energy ≤ 4*Complex.normSq z) :
    Real.sqrt energy/(2*d) ≤ ‖z/(d:ℂ)‖ := by
  have hs : Real.sqrt energy ≤ 2*‖z‖ := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ 2*‖z‖)).mp
    rw [Real.sq_sqrt hEnergy]
    rw [Complex.normSq_eq_norm_sq] at hScore
    nlinarith only [hScore]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  calc
    _=(Real.sqrt energy/2)/d := by ring
    _≤‖z‖/d := div_le_div_of_nonneg_right (by linarith only [hs]) hd.le

end NLAIndividualDyadicSigns
end
