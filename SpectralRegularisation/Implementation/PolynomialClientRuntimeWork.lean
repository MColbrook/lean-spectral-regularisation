module

/- Runtime analysis of the actual polynomial clients. Fixed radix/exponent
   estimates are mathematical bounds; no real power/logarithm is executed. -/
public import SpectralRegularisation.Implementation.PolynomialMultipointWork
public import SpectralRegularisation.Implementation.ToomBackendRuntimeWork

@[expose] public section

noncomputable section
namespace NLAPolynomialClientRuntime
open NLAFixedArityToom NLAToomProductBackend NLAPolynomialRemainderUniformClock

def exponent (M : ℕ) : ℝ := 1+(M:ℝ)⁻¹
def multiplicationConstant (M : ℕ) : ℝ := (rootConstant (2^M)*(2^M)^2 : ℕ)

theorem leafClock_power_bound (M count : ℕ) (hM : 0 < M) (hCount : 0 < count) :
    (rootConstant (2^M)*(2*(2^M)-1)^Nat.clog (2^M) count)^M ≤
      (rootConstant (2^M)*(2^M)^2)^M*count^(M+1) := by
  let k : ℕ := 2^M
  let level := Nat.clog k count
  have hK : 2 ≤ k := by
    have h := Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ M by omega)
    simpa only [pow_one] using h
  have hLeaf := fixed_radix_leaf_power_bound M level
  have hN : k^level ≤ k*count := by
    have h : paddedCount k count < k*count := by
      simpa only [Nat.max_eq_right (by omega : 1 ≤ count)] using paddedCount_lt_radix_mul k count hK
    exact h.le
  have hKPower : k^(M+1) ≤ (k^2)^M := by
    rw [show (k^2)^M = k^(2*M) from (pow_mul k 2 M).symm]
    exact Nat.pow_le_pow_right (by omega : 1 ≤ k) (by omega)
  calc
    _ = (rootConstant k)^M*((2*k-1)^level)^M := by rw [mul_pow]
    _ ≤ (rootConstant k)^M*(k^level)^(M+1) := Nat.mul_le_mul_left _ hLeaf
    _ ≤ (rootConstant k)^M*(k*count)^(M+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN _)
    _ = (rootConstant k)^M*k^(M+1)*count^(M+1) := by rw [mul_pow];ring
    _ ≤ (rootConstant k)^M*(k^2)^M*count^(M+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hKPower)
    _ = _ := by rw [mul_pow]

theorem leafClock_le_real_power (M count : ℕ) (hM : 0 < M) (hCount : 0 < count) :
    (rootConstant (2^M)*(2*(2^M)-1)^Nat.clog (2^M) count : ℕ) ≤
      multiplicationConstant M*(count:ℝ)^exponent M := by
  have hBound := leafClock_power_bound M count hM hCount
  have hCast : ((rootConstant (2^M)*(2*(2^M)-1)^Nat.clog (2^M) count : ℕ):ℝ)^M ≤
      multiplicationConstant M^M*(count:ℝ)^(M+1) := by unfold multiplicationConstant;exact_mod_cast hBound
  have hMreal : (M:ℝ) ≠ 0 := by positivity
  have hPower : ((count:ℝ)^exponent M)^M = (count:ℝ)^(M+1) := by
    calc
      _ = ((count:ℝ)^exponent M)^(M:ℝ) := (Real.rpow_natCast _ _).symm
      _ = (count:ℝ)^(exponent M*(M:ℝ)) := (Real.rpow_mul (by positivity) _ _).symm
      _ = (count:ℝ)^((M+1:ℕ):ℝ) := by congr 1;unfold exponent;push_cast;field_simp
      _ = _ := Real.rpow_natCast _ _
  apply (Real.rpow_le_rpow_iff (by positivity) (by dsimp [multiplicationConstant,rootConstant];positivity)
    (show 0 < (M:ℝ) by positivity)).mp
  rw [Real.rpow_natCast,Real.rpow_natCast,mul_pow,hPower]
  exact hCast

theorem exponent_ge_one (M : ℕ) : 1 ≤ exponent M := by
  have hInv : 0 ≤ (M:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg M)
  unfold exponent
  linarith

theorem productClockBound_le (M U : ℕ) (hM : 0 < M) (hU : 0 < U) :
    (productClockBound (2^M) U:ℝ) ≤
      (multiplicationConstant M*(2:ℝ)^exponent M)*(U:ℝ)^exponent M := by
  have h := leafClock_le_real_power M (2*U) hM (by omega)
  change (productClockBound (2^M) U:ℝ) ≤ multiplicationConstant M*((2*U:ℕ):ℝ)^exponent M at h
  calc
    _ ≤ multiplicationConstant M*((2*U:ℕ):ℝ)^exponent M := h
    _ = _ := by push_cast;rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : (0:ℝ) ≤ U)];ring

theorem natural_le_power (M U : ℕ) (hU : 1 ≤ U) : (U:ℝ) ≤ (U:ℝ)^exponent M := by
  have h := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hU : (1:ℝ) ≤ U) (exponent_ge_one M)
  simpa only [Real.rpow_one] using h

def divisionConstant (M : ℕ) : ℝ := 2*(multiplicationConstant M*(2:ℝ)^exponent M)+642

theorem uniformDivisionClock_le (M U : ℕ) (hM : 0 < M) (hU : 0 < U) :
    (uniformDivisionClock (2^M) U:ℝ) ≤
      divisionConstant M*((Nat.clog 2 U:ℝ)+1)*(U:ℝ)^exponent M := by
  let V : ℝ := (U:ℝ)^exponent M
  let B : ℝ := multiplicationConstant M*(2:ℝ)^exponent M
  let K : ℝ := Nat.clog 2 U
  let A : ℝ := productClockBound (2^M) U
  have hV : 0 ≤ V := by positivity
  have hUOne : (1:ℝ) ≤ U := by exact_mod_cast hU
  have hOne : 1 ≤ V := Real.one_le_rpow hUOne (by have h := exponent_ge_one M;linarith)
  have hUSize : (U:ℝ) ≤ V := natural_le_power M U (by omega)
  have hA : A ≤ B*V := productClockBound_le M U hM hU
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hInside : 2*A+96*(U:ℝ)+102 ≤ (2*B+198)*V := by nlinarith only [hA,hUSize,hOne]
  have hTail : 2*A+276*(U:ℝ)+366 ≤ (2*B+642)*V := by nlinarith only [hA,hUSize,hOne]
  have hTimes := mul_le_mul_of_nonneg_left hInside hK
  have hThree := mul_le_mul_of_nonneg_left hOne (show 0 ≤ 3*K by positivity)
  have hCoeff : (2*B+201)*K+(2*B+642) ≤ (2*B+642)*(K+1) := by nlinarith only [hK]
  calc
    _ = K*(2*A+96*(U:ℝ)+102)+(2*A+276*(U:ℝ)+366)+3*K := by
      simp only [uniformDivisionClock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      dsimp only [K,A]
      ring
    _ ≤ K*((2*B+198)*V)+(2*B+642)*V+3*K*V := by nlinarith only [hTimes,hTail,hThree]
    _ = ((2*B+201)*K+(2*B+642))*V := by ring
    _ ≤ ((2*B+642)*(K+1))*V := mul_le_mul_of_nonneg_right hCoeff hV
    _ = _ := rfl

theorem multiplicationConstant_positive (M : ℕ) : 0 < multiplicationConstant M := by
  unfold multiplicationConstant rootConstant
  positivity

theorem divisionConstant_positive (M : ℕ) : 0 < divisionConstant M := by
  unfold divisionConstant
  have h := multiplicationConstant_positive M
  positivity

def pairConstant (M : ℕ) : ℝ := 2*divisionConstant M*(4:ℝ)^exponent M+159

theorem pairClock_le (M R : ℕ) (hM : 0 < M) (hR : 0 < R) :
    (NLAPolynomialRemainderPairTree.pairClock (2^M) R:ℝ) ≤
      pairConstant M*((Nat.clog 2 R:ℝ)+3)*(R:ℝ)^exponent M := by
  let V : ℝ := (R:ℝ)^exponent M
  let K : ℝ := (Nat.clog 2 R:ℝ)+3
  let B : ℝ := divisionConstant M*(4:ℝ)^exponent M
  have hV : 0 ≤ V := by positivity
  have hOne : 1 ≤ V := Real.one_le_rpow (by exact_mod_cast hR : (1:ℝ) ≤ R)
    (by have h := exponent_ge_one M;linarith)
  have hRSize : (R:ℝ) ≤ V := natural_le_power M R (by omega)
  have hK : 1 ≤ K := by
    have h : (0:ℝ) ≤ Nat.clog 2 R := Nat.cast_nonneg _
    dsimp [K]
    linarith
  have hPowR : R ≤ 2^Nat.clog 2 R := Nat.le_pow_clog (by decide) R
  have hPow : 2*R+1 ≤ 2^(Nat.clog 2 R+2) := by
    rw [pow_add]
    norm_num
    omega
  have hLog : Nat.clog 2 (2*R+1) ≤ Nat.clog 2 R+2 := Nat.clog_le_of_le_pow hPow
  have hLogReal : (Nat.clog 2 (2*R+1):ℝ)+1 ≤ K := by dsimp [K];exact_mod_cast (by omega : Nat.clog 2 (2*R+1)+1 ≤ Nat.clog 2 R+3)
  have hPower : ((2*R+1:ℕ):ℝ)^exponent M ≤ (4:ℝ)^exponent M*V := by
    have hSize : ((2*R+1:ℕ):ℝ) ≤ 4*(R:ℝ) := by exact_mod_cast (by omega : 2*R+1 ≤ 4*R)
    have hExp : 0 ≤ exponent M := (by norm_num : (0:ℝ) ≤ 1).trans (exponent_ge_one M)
    have h := Real.rpow_le_rpow (by positivity) hSize hExp
    simpa only [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity : (0:ℝ) ≤ R)] using h
  have hDiv := uniformDivisionClock_le M (2*R+1) hM (by omega)
  have hDivBound : (uniformDivisionClock (2^M) (2*R+1):ℝ) ≤ B*K*V := by
    calc
      _ ≤ divisionConstant M*((Nat.clog 2 (2*R+1):ℝ)+1)*((2*R+1:ℕ):ℝ)^exponent M := hDiv
      _ ≤ divisionConstant M*K*((4:ℝ)^exponent M*V) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hLogReal (divisionConstant_positive M).le
        · exact hPower
        · positivity
        · exact mul_nonneg (divisionConstant_positive M).le (by linarith)
      _ = _ := by dsimp [B];ring
  have hTail : 38*(R:ℝ)+121 ≤ 159*V := by nlinarith only [hRSize,hOne]
  have hScale := mul_le_mul_of_nonneg_right hK (show 0 ≤ 159*V by positivity)
  calc
    _ = 2*(uniformDivisionClock (2^M) (2*R+1):ℝ)+38*(R:ℝ)+121 := by
      simp only [NLAPolynomialRemainderPairTree.pairClock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    _ ≤ 2*(B*K*V)+159*V := by nlinarith only [hDivBound,hTail]
    _ ≤ (2*B+159)*K*V := by nlinarith only [hScale]
    _ = _ := by dsimp only [B,K,V,pairConstant];ring

theorem scaled_power_le (M A R L : ℕ) (hA : 0 < A) (hR : 0 < R) (hSize : A*R ≤ L) :
    (A:ℝ)*(R:ℝ)^exponent M ≤ (L:ℝ)^exponent M := by
  have hBase := natural_le_power M A (by omega)
  calc
    _ ≤ (A:ℝ)^exponent M*(R:ℝ)^exponent M := mul_le_mul_of_nonneg_right hBase (by positivity)
    _ = ((A*R:ℕ):ℝ)^exponent M := by push_cast;rw [Real.mul_rpow (by positivity : (0:ℝ) ≤ A) (by positivity : (0:ℝ) ≤ R)]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hSize)
      ((by norm_num : (0:ℝ) ≤ 1).trans (exponent_ge_one M))

end NLAPolynomialClientRuntime
