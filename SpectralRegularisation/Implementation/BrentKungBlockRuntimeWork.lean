module

public import SpectralRegularisation.Implementation.BrentKungBlockCallerWork

@[expose] public section

noncomputable section
namespace NLABrentKungBlockRuntime
open NLAExternalUniformMatrixBackend NLABrentKungLoop NLABrentKungBlockCount
open NLABrentKungBlockExecution

def analysisExponent (backend : UniformBackend) : ℝ := max backend.exponent (7/3:ℝ)
def projectionExponent (backend : UniformBackend) : ℝ := (1+analysisExponent backend)/2
def projectionConstant (backend : UniformBackend) : ℝ := 20*(backend.constant+208)

theorem analysisExponent_bounds (backend : UniformBackend) :
    (7/3:ℝ) ≤ analysisExponent backend ∧ analysisExponent backend < (119/50:ℝ) := by
  constructor
  · exact le_max_right _ _
  · exact max_lt_iff.mpr ⟨backend.exponent_below_238,by norm_num⟩

theorem projectionExponent_bounds (backend : UniformBackend) :
    (5/3:ℝ) ≤ projectionExponent backend ∧ projectionExponent backend < (169/100:ℝ) := by
  have h := analysisExponent_bounds backend
  unfold projectionExponent
  constructor <;> linarith

theorem fixed_seven_polynomial_rate_gap (backend : UniformBackend) :
    (1/2:ℝ)+(1+1/7) < projectionExponent backend := by
  have h := (projectionExponent_bounds backend).1
  linarith

theorem projectionConstant_positive (backend : UniformBackend) : 0 < projectionConstant backend := by
  have h := backend.constant_positive
  unfold projectionConstant
  positivity

theorem blockClock_weighted (backend : UniformBackend) (k e : ℕ) (hk : 0 < k) :
    blockClock backend k e ≤ (backend.constant+208)*((blockCount e k+1:ℕ):ℝ)*(k:ℝ)^analysisExponent backend := by
  let X : ℝ := (k:ℝ)^analysisExponent backend
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hEta := analysisExponent_bounds backend
  have hEta0 : 0 ≤ analysisExponent backend := by linarith
  have hOne : 1 ≤ X := Real.one_le_rpow hK hEta0
  have hX : 0 ≤ X := (by norm_num : (0:ℝ) ≤ 1).trans hOne
  have hSquare : ((k*k:ℕ):ℝ) ≤ X := by
    simpa only [Real.rpow_two,pow_two,Nat.cast_mul] using
      Real.rpow_le_rpow_of_exponent_le hK (by linarith : (2:ℝ) ≤ analysisExponent backend)
  have hOld : ((max 1 k:ℕ):ℝ)^backend.exponent ≤ X := by
    rw [Nat.max_eq_right hk]
    exact Real.rpow_le_rpow_of_exponent_le hK (le_max_left _ _)
  have hScaled := mul_le_mul_of_nonneg_left hOld backend.constant_positive.le
  have h78 := mul_le_mul_of_nonneg_left hSquare (by norm_num : (0:ℝ) ≤ 78)
  have h61 := mul_le_mul_of_nonneg_left hOne (by norm_num : (0:ℝ) ≤ 61)
  have hRound : roundBudget backend k ≤ (backend.constant+208)*X := by
    unfold roundBudget
    have hMore := mul_le_mul_of_nonneg_right (by norm_num : (139:ℝ) ≤ 208) hX
    linarith only [hScaled,h78,h61,hMore]
  have h19 := mul_le_mul_of_nonneg_left hSquare (by norm_num : (0:ℝ) ≤ 19)
  have h50 := mul_le_mul_of_nonneg_left hOne (by norm_num : (0:ℝ) ≤ 50)
  have hTail : 19*((k*k:ℕ):ℝ)+50 ≤ (backend.constant+208)*X := by
    have hCoeff : (69:ℝ) ≤ backend.constant+208 := by linarith [backend.constant_positive]
    have hMore := mul_le_mul_of_nonneg_right hCoeff hX
    linarith only [h19,h50,hMore]
  have hTotal := add_le_add (mul_le_mul_of_nonneg_left hRound (Nat.cast_nonneg (blockCount e k))) hTail
  unfold blockClock
  calc
    (blockCount e k:ℝ)*roundBudget backend k+19*((k*k:ℕ):ℝ)+50 =
        (blockCount e k:ℝ)*roundBudget backend k+(19*((k*k:ℕ):ℝ)+50) := by ring
    _ ≤ (blockCount e k:ℝ)*((backend.constant+208)*X)+(backend.constant+208)*X := hTotal
    _ = (backend.constant+208)*((blockCount e k+1:ℕ):ℝ)*(k:ℝ)^analysisExponent backend := by
      simp only [Nat.cast_add,Nat.cast_one]
      dsimp [X]
      ring

/-- Exact cost algebra for the proved repeated-addition chunk count. No
square root or quotient is used by the program. -/
theorem weighted_chunks_bound (eta : ℝ) (hEta : 1 ≤ eta) (hEtaUpper : eta ≤ 3)
    (e k : ℕ) (hk : 0 < k) (hCapacity : k*k ≤ 4*max 1 e) :
    ((blockCount e k+1:ℕ):ℝ)*(k:ℝ)^eta ≤ 20*((max 1 e:ℕ):ℝ)^((1+eta)/2) := by
  let E : ℝ := ((max 1 e:ℕ):ℝ)
  let K : ℝ := (k:ℝ)
  let p : ℝ := (eta-1)/2
  have hE : 1 ≤ E := by dsimp [E];exact_mod_cast le_max_left 1 e
  have hE0 : 0 ≤ E := by linarith
  have hEP : 0 < E := by linarith
  have hK : 0 < K := by dsimp [K];exact_mod_cast hk
  have hK0 : 0 ≤ K := hK.le
  have hp : 0 ≤ p := by dsimp [p];linarith
  have hp1 : p ≤ 1 := by dsimp [p];linarith
  have hSquare : K^2 ≤ 4*E := by
    have h : k^2 ≤ 4*max 1 e := by simpa only [pow_two] using hCapacity
    dsimp [K,E]
    exact_mod_cast h
  have hEE : E ≤ E^2 := by nlinarith only [mul_nonneg hE0 (sub_nonneg.mpr hE)]
  have hLinear : K ≤ 2*E := by
    by_contra h
    have hA : 0 < K-2*E := by linarith
    have hB : 0 < K+2*E := by linarith
    have hProduct := mul_pos hA hB
    nlinarith only [hProduct,hSquare,hEE]
  have hCount : ((blockCount e k+1:ℕ):ℝ)*K ≤ 5*E := by
    have hCovered : (blockCount e k:ℝ)*K ≤ (e:ℝ)+K := by
      dsimp [K]
      exact_mod_cast (covered_length_lt e k hk).le
    have hInput : (e:ℝ) ≤ E := by dsimp [E];exact_mod_cast le_max_right 1 e
    simp only [Nat.cast_add,Nat.cast_one]
    nlinarith only [hCovered,hInput,hLinear]
  have hPower : (K^2)^p ≤ 4*E^p := by
    have hMon := Real.rpow_le_rpow (sq_nonneg K) hSquare hp
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hE0] at hMon
    have hFour : (4:ℝ)^p ≤ 4 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hp1
    exact hMon.trans (mul_le_mul_of_nonneg_right hFour (Real.rpow_nonneg hE0 p))
  have hSplit : K^eta=K*(K^2)^p := by
    calc
      K^eta=K^((1:ℝ)+(2:ℝ)*p) := by congr 1;dsimp [p];ring
      _=K*(K^2)^p := by rw [Real.rpow_add hK,Real.rpow_one,Real.rpow_mul hK0,Real.rpow_two]
  have hEnd : E*E^p=E^((1+eta)/2) := by
    calc
      E*E^p=E^(1:ℝ)*E^p := by rw [Real.rpow_one]
      _=E^(1+p) := (Real.rpow_add hEP _ _).symm
      _=E^((1+eta)/2) := by congr 1;dsimp [p];ring
  calc
    ((blockCount e k+1:ℕ):ℝ)*K^eta=
        (((blockCount e k+1:ℕ):ℝ)*K)*(K^2)^p := by rw [hSplit];ring
    _ ≤ (5*E)*(4*E^p) :=
      mul_le_mul hCount hPower (Real.rpow_nonneg (sq_nonneg K) p) (by positivity)
    _ = 20*(E*E^p) := by ring
    _ = 20*E^((1+eta)/2) := by rw [hEnd]

theorem blockClock_near_sqrt (backend : UniformBackend) (k e : ℕ)
    (hk : 0 < k) (hCapacity : k*k ≤ 4*max 1 e) :
    blockClock backend k e ≤ projectionConstant backend*((max 1 e:ℕ):ℝ)^projectionExponent backend := by
  have hEta := analysisExponent_bounds backend
  have hWeight := weighted_chunks_bound (analysisExponent backend) (by linarith) (by linarith) e k hk hCapacity
  have hC : 0 ≤ backend.constant+208 := by linarith [backend.constant_positive]
  calc
    blockClock backend k e ≤ (backend.constant+208)*
        (((blockCount e k+1:ℕ):ℝ)*(k:ℝ)^analysisExponent backend) := by
      simpa only [mul_assoc] using blockClock_weighted backend k e hk
    _ ≤ (backend.constant+208)*(20*((max 1 e:ℕ):ℝ)^((1+analysisExponent backend)/2)) :=
      mul_le_mul_of_nonneg_left hWeight hC
    _ = projectionConstant backend*((max 1 e:ℕ):ℝ)^projectionExponent backend := by
      unfold projectionConstant projectionExponent
      ring

end NLABrentKungBlockRuntime
