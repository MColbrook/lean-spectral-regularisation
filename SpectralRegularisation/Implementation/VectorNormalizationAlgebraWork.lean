module

public import SpectralRegularisation.Implementation.VectorRawScaleWork
public import SpectralRegularisation.Implementation.VectorComponentMaxRootWork
public import SpectralRegularisation.Implementation.RootDyadicNormRootWork
public import SpectralRegularisation.Implementation.NormBisectionRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorNormalizationAlgebra
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAVectorSquaredSumProgram NLAVectorSquaredSumData
open NLAVectorComponentMax NLAVectorRawScale

theorem value_congr (count source stride source' stride' : ℕ)
    (memory memory' : ℕ → ℝ)
    (h : ∀ i < count, readComplex memory source (stride*i) =
      readComplex memory' source' (stride'*i)) :
    value count stride source memory = value count stride' source' memory' := by
  induction count with
  | zero => simp [value]
  | succ count ih =>
    rw [value_succ, value_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    have he := congrArg Complex.re (h count (Nat.lt_succ_self count))
    have hi := congrArg Complex.im (h count (Nat.lt_succ_self count))
    simp only [readComplex] at he hi
    simp only [Nat.mul_assoc] at he hi ⊢
    rw [he, hi]

theorem scale_value (count base : ℕ) (scalar : ℝ) (initial final : MachineState)
    (hc : scalar ≠ 0) (h : NLAVectorRawScale.Result count base (scalar:ℂ) initial final) :
    value count 1 base final.memory = value count 1 base initial.memory / scalar^2 := by
  have hwords : ∀ i < count,
      readComplex final.memory base (1*i) =
        readComplex (fun x => initial.memory x/scalar) base (1*i) := by
    intro i hi
    obtain ⟨hr, hm⟩ := real_components count base scalar initial final h i hi
    apply Complex.ext
    · simpa only [readComplex, one_mul] using hr
    · simpa only [readComplex, one_mul] using hm
  rw [value_congr count base 1 base 1 final.memory
    (fun x => initial.memory x/scalar) hwords, scaled_value count 1 base initial.memory scalar hc]

theorem dimension_window (count : ℕ) (x : ℝ) (hl : 1 ≤ x) (hu : x ≤ 2*(count:ℝ)) :
    0 < x ∧ x ≤ (4:ℝ)^(count+1) ∧ 1 ≤ (4:ℝ)^(count+1)*x := by
  have hp : 1 ≤ (4:ℝ)^(count+1) := one_le_pow₀ (by norm_num)
  have hn := NLARootDyadicNormEstimate.nat_le_four_pow count
  have hpow : 0 ≤ (4:ℝ)^count := pow_nonneg (by norm_num) _
  have hcap : 2*(count:ℝ) ≤ (4:ℝ)^(count+1) := by
    rw [pow_succ]
    nlinarith
  refine ⟨lt_of_lt_of_le (by norm_num) hl, hu.trans hcap, ?_⟩
  calc
    1 ≤ (4:ℝ)^(count+1) := hp
    _ ≤ (4:ℝ)^(count+1)*x := by nlinarith

theorem refine_square_window (x estimate : ℝ) (hx : 0 < x) (he : 0 < estimate)
    (hl : x ≤ estimate^2) (hu : estimate^2 ≤ (81/64:ℝ)*x) :
    (64/81:ℝ) ≤ x/estimate^2 ∧ x/estimate^2 ≤ 1 := by
  have he2 : 0 < estimate^2 := sq_pos_of_pos he
  constructor
  · apply (le_div_iff₀ he2).2
    nlinarith
  · apply (div_le_iff₀ he2).2
    simpa using hl

theorem final_positive_rescaling (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (z : ℂ) :
    0 < a*b ∧ (z/(a:ℂ))/(b:ℂ) = z/((a*b:ℝ):ℂ) := by
  refine ⟨mul_pos ha hb, ?_⟩
  rw [Complex.ofReal_mul, div_div]

theorem sqrt_window (x : ℝ) (hl : (64/81:ℝ) ≤ x) (hu : x ≤ 1) :
    (8/9:ℝ) ≤ Real.sqrt x ∧ Real.sqrt x ≤ 1 := by
  have hx : 0 ≤ x := by linarith
  have hs := Real.sq_sqrt hx
  have hp := Real.sqrt_nonneg x
  constructor <;> nlinarith

end NLAVectorNormalizationAlgebra
end
