module

/- Real-power form of the already actual uniform multiplication clock. -/
public import SpectralRegularisation.Implementation.ToomProductBackendWork

@[expose] public section

noncomputable section
namespace NLAToomBackendRuntime
open DeterministicSpectralRegularisation NLAToomRootProgram NLAToomRootExecution NLAToomProductBackend

theorem rootClock_le_real_power (M count : ℕ) (hM : 0 < M) (hCount : 0 < count) :
    (rootClock (2^M) count : ℝ) ≤
      (rootConstant (2^M)*(2^M)^2 : ℕ)*(count : ℝ)^(1+(M : ℝ)⁻¹) := by
  have hBound := fixed_radix_rootClock_power_bound M count hM hCount
  have hCast : (rootClock (2^M) count : ℝ)^M ≤
      (rootConstant (2^M)*(2^M)^2 : ℕ)^M*(count : ℝ)^(M+1) := by exact_mod_cast hBound
  have hMreal : (M : ℝ) ≠ 0 := by positivity
  have hPower : ((count : ℝ)^(1+(M : ℝ)⁻¹))^M = (count : ℝ)^(M+1) := by
    calc
      _ = ((count : ℝ)^(1+(M : ℝ)⁻¹))^(M : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (count : ℝ)^((1+(M : ℝ)⁻¹)*(M : ℝ)) := (Real.rpow_mul (by positivity) _ _).symm
      _ = (count : ℝ)^((M+1 : ℕ) : ℝ) := by congr 1;push_cast;field_simp
      _ = _ := Real.rpow_natCast _ _
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) (show 0 < (M : ℝ) by positivity)).mp
  rw [Real.rpow_natCast,Real.rpow_natCast,mul_pow,hPower]
  exact hCast

/-- For every fixed positive `M`, ONE fixed program handles all positive runtime
    counts, with linear scratch and a derived exponent `1+1/M` clock. -/
theorem exists_uniform_backend (M : ℕ) (hM : 0 < M) :
    ∃ (code : Program) (scratch clock : ℕ → ℕ) (C : ℝ), 0 < C ∧
      NLANewtonStepMachine.ProductBackend code scratch clock ∧
      (∀ count, scratch count = 67*(2^M)*count) ∧
      ∀ count, 0 < count → (clock count : ℝ) ≤ C*(count : ℝ)^(1+(M : ℝ)⁻¹) := by
  have hK : 2 ≤ (2 : ℕ)^M := by
    have h := Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ M by omega)
    simpa only [pow_one] using h
  refine ⟨rootProgram (2^M),scratchWords (2^M),rootClock (2^M),
    (rootConstant (2^M)*(2^M)^2 : ℕ),?_,productBackend (2^M) hK,?_,?_⟩
  · dsimp [rootConstant];positivity
  · intro count;rfl
  · intro count hCount
    exact rootClock_le_real_power M count hM hCount

end NLAToomBackendRuntime
