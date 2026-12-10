module

public import SpectralRegularisation.Implementation.PolynomialArrayInterpolationReconstructWork
public import SpectralRegularisation.Implementation.PolynomialInterpolationRuntimeWork

@[expose] public section

/-! Actual scalar interpolation overhead is charged once per executed row.
This retains the fixed Toom exponent; no quasilinear or stopped-core claim. -/
noncomputable section
namespace NLAPolynomialArrayInterpolationRuntime
open DeterministicSpectralRegularisation
open NLAPolynomialArrayInterpolationProgram NLAPolynomialArrayInterpolationData
open NLAPolynomialArrayInterpolationInvariant NLAPolynomialArrayInterpolationCaller

def clockConstant (M : ℕ) : ℝ := NLAPolynomialInterpolationRuntime.clockConstant M+40

theorem clockConstant_positive (M : ℕ) : 0<clockConstant M := by
  have h := NLAPolynomialInterpolationRuntime.clockConstant_positive M
  dsimp only [clockConstant]
  linarith

theorem total_clock_bound (M E L : ℕ) (hM : 0<M) :
    ((E*(NLAPolynomialInterpolationExecution.interpolationClock (2^M) L+30*L+45)+19 : ℕ) : ℝ) ≤
      clockConstant M*(E+1 : ℝ)*((Nat.clog 2 (L+2) : ℝ)+6)^2*
        (L+2 : ℝ)^NLAPolynomialClientRuntime.exponent M := by
  let F : ℝ := ((Nat.clog 2 (L+2) : ℝ)+6)^2
  let V : ℝ := (L+2 : ℝ)^NLAPolynomialClientRuntime.exponent M
  let T : ℝ := F*V
  have hF : 1 ≤ F := by
    have h : (0:ℝ) ≤ (Nat.clog 2 (L+2) : ℝ) := Nat.cast_nonneg _
    dsimp only [F]
    nlinarith
  have hV : 0 ≤ V := by dsimp only [V];positivity
  have hT : 0 ≤ T := by dsimp only [T];positivity
  have hSize : (L+2 : ℝ) ≤ T := by
    have h : (L+2 : ℝ) ≤ V := by
      simpa only [V,Nat.cast_add,Nat.cast_ofNat] using
        NLAPolynomialClientRuntime.natural_le_power M (L+2) (by omega)
    change (L+2 : ℝ) ≤ F*V
    nlinarith
  have hC := NLAPolynomialInterpolationRuntime.clockConstant_positive M
  have hE : (0:ℝ) ≤ E := Nat.cast_nonneg _
  have hL : (0:ℝ) ≤ L := Nat.cast_nonneg _
  have hFast := NLAPolynomialInterpolationRuntime.interpolationClock_bound M L hM
  push_cast at hFast
  change (NLAPolynomialInterpolationExecution.interpolationClock (2^M) L : ℝ) ≤
    NLAPolynomialInterpolationRuntime.clockConstant M*F*V at hFast
  rw [mul_assoc] at hFast
  have hOverhead : ((30*L+45 : ℕ) : ℝ) ≤ 30*T := by
    push_cast
    nlinarith
  have hRound : ((NLAPolynomialInterpolationExecution.interpolationClock (2^M) L+30*L+45 : ℕ) : ℝ) ≤
      (NLAPolynomialInterpolationRuntime.clockConstant M+30)*T := by
    push_cast at *
    linarith
  have hExtra : 0 ≤ (10*(E:ℝ)+NLAPolynomialInterpolationRuntime.clockConstant M+30)*T := by positivity
  calc
    _ = (E:ℝ)*((NLAPolynomialInterpolationExecution.interpolationClock (2^M) L+30*L+45 : ℕ) : ℝ)+19 := by
      push_cast;ring
    _ ≤ (E:ℝ)*((NLAPolynomialInterpolationRuntime.clockConstant M+30)*T)+10*T := by
      exact add_le_add (mul_le_mul_of_nonneg_left hRound hE) (by nlinarith)
    _ ≤ clockConstant M*(E+1 : ℝ)*T := by
      dsimp only [clockConstant]
      nlinarith
    _ = clockConstant M*(E+1 : ℝ)*F*V := by dsimp only [T];ring

theorem arrayProgram_in_caller_cost (M : ℕ) (hM : 0<M)
    (before after : Program) (stop : Instruction) (E L source output : ℕ)
    (s : MachineState) (hBefore : valuesEnd source E L ≤ output)
    (hpc : s.pc=before.length) (hE : s.indices 0=E) (hL : s.indices 1=L)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) :
    ∃ ticks t, execute (embedProgram before (arrayProgram (2^M)) after stop) ticks s=some t ∧
      (embedProgram before (arrayProgram (2^M)) after stop)[t.pc]?=some stop ∧
      (ticks:ℝ) ≤ clockConstant M*(E+1 : ℝ)*((Nat.clog 2 (L+2) : ℝ)+6)^2*
        (L+2 : ℝ)^NLAPolynomialClientRuntime.exponent M ∧
      Completed t.memory s.memory source output E E L ∧
      (∀ z, z<output → t.memory z=s.memory z) ∧
      (∀ z, (z<output ∨ valuesEnd output E L ≤ z) →
        (z<temporaryValues output E L ∨ endAddress (2^M) output E L ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 9760 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have hk : 2 ≤ 2^M := by
    have h := Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ M by omega)
    simpa only [pow_one] using h
  obtain ⟨ticks,t,he,hAt,ht,hc,hPrefix,hm,hi,hr⟩ :=
    arrayProgram_in_caller before after stop (2^M) E L source output hk s hBefore hpc hE hL hSource hOutput
  refine ⟨ticks,t,he,hAt,?_,hc,hPrefix,hm,hi,hr⟩
  exact (show (ticks:ℝ) ≤ (E*(NLAPolynomialInterpolationExecution.interpolationClock (2^M) L+30*L+45)+19 : ℕ) by exact_mod_cast ht).trans
    (total_clock_bound M E L hM)

end NLAPolynomialArrayInterpolationRuntime
