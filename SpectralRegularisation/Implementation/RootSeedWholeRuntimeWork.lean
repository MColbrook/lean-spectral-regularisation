module

public import SpectralRegularisation.Implementation.RootSeedWholeProgramWork
public import SpectralRegularisation.Implementation.RootSeedPrefixRuntimeWork

@[expose] public section

/-! The actual whole seed has one cubic/polylogarithmic clock constant,
fixed before all literal n,A,delta inputs. The executed coefficient frontier
and the prelude discharge the allocator profile; no runtime premise remains. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedWholeRuntime
open DeterministicSpectralRegularisation NLARootSeedPrefixProgram
  NLARootSeedPrefixRuntime NLARootSeedWholeProgram NLARootSeedLiteralPrefix
  NLARootSeedOriginalLog NLARootGlobalExponentBudget
open scoped Matrix.Norms.L2Operator

def seedCoefficient (q R : ℕ) (C IC : ℝ) : ℝ := prefixCoefficient q R C+IC+1000

theorem seed_coefficient_positive (q R : ℕ) (C IC : ℝ) (hC : 0 < C) (hIC : 0 ≤ IC) :
    0 < seedCoefficient q R C IC := by
  have h := prefix_coefficient_positive q R C hC
  unfold seedCoefficient
  positivity

theorem actual_timeBudget_bound (q R : ℕ) (C IC : ℝ) (hC : 0 < C) (hIC : 0 ≤ IC)
    (n : ℕ) (A : CMatrix n) (delta : ℝ) (hn : 2 ≤ n) (hd : 0 < delta) (hu : delta ≤ 1) :
    timeBudget q R C (literalInput n A delta)+(IC+900)*((n:ℝ)+1)^3+7 ≤
      seedCoefficient q R C IC*((n:ℝ)+1)^3*(logBudget ((n:ℝ)/delta))^12 := by
  let N := ((n:ℝ)+1)^3
  let G := logBudget ((n:ℝ)/delta)
  have hFields := literal_input_fields n A delta
  have hPointer : (literalInput n A delta).indices 15 ≤ ((literalInput n A delta).indices 0+1)^2 := by
    rw [hFields.2.1]
    exact NLARootSeedLiteralPrelude.literal_input_pointer_bound n A delta hn
  have hPrefix := prefix_timeBudget_bound q R C (literalInput n A delta) hC
    (by simpa only [hFields.2.1] using hn)
    (by simpa only [hFields.2.2.2.1] using hd)
    (by simpa only [hFields.2.2.2.1] using hu) hPointer
  rw [hFields.2.1,hFields.2.2.2.1] at hPrefix
  change timeBudget q R C (literalInput n A delta) ≤ prefixCoefficient q R C*N*G^12 at hPrefix
  have hBase : (1:ℝ) ≤ (n:ℝ)+1 := by
    have h := (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    linarith only [h]
  have hOne : (1:ℝ) ≤ N := one_le_pow₀ hBase
  have hG : (1:ℝ) ≤ G := (by norm_num : (1:ℝ) ≤ 7).trans
    (logBudget_ge_seven n delta hn hd hu)
  have hPow : (1:ℝ) ≤ G^12 := one_le_pow₀ hG
  have hLift := mul_le_mul_of_nonneg_left hPow
    (mul_nonneg (by linarith only [hIC] : (0:ℝ) ≤ IC+1000) (by positivity : (0:ℝ) ≤ N))
  simp only [mul_one] at hLift
  unfold seedCoefficient
  change timeBudget q R C (literalInput n A delta)+(IC+900)*N+7 ≤
    (prefixCoefficient q R C+IC+1000)*N*G^12
  nlinarith only [hPrefix,hLift,hOne]

theorem exists_fixed_seed_program_with_rate :
    ∃ (p : Program) (q R iq iR : ℕ) (K : ℝ),0 < K ∧
      ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),2 ≤ n → 0 < delta → delta ≤ 1 → ‖A‖ ≤ 1 →
        ∃ ticks final,execute p ticks (initialState n A delta)=some final ∧ Halted p final ∧
          NLARootSeedWholeProgram.Result q R iq iR (literalInput n A delta) final ∧
          (ticks:ℝ) ≤ K*((n:ℝ)+1)^3*(logBudget ((n:ℝ)/delta))^12 := by
  obtain ⟨p,q,R,iq,iR,C,IC,hC,hIC,hProgram⟩ := exists_fixed_seed_program
  refine ⟨p,q,R,iq,iR,seedCoefficient q R C IC,seed_coefficient_positive q R C IC hC hIC.le,?_⟩
  intro n A delta hn hd hu hA
  obtain ⟨ticks,final,he,hh,hClock,hResult⟩ := hProgram n A delta hn hd hu hA
  exact ⟨ticks,final,he,hh,hResult,hClock.trans (actual_timeBudget_bound q R C IC hC hIC.le n A delta hn hd hu)⟩

end NLARootSeedWholeRuntime
end
