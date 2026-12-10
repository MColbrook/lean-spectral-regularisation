module

public import SpectralRegularisation.Implementation.PolynomialArrayEvaluationCallerWork
public import SpectralRegularisation.Implementation.PolynomialMultipointRuntimeWork

@[expose] public section

/-! Honest scalar-client overhead, multiplied by the actually executed row
count. This is not yet the polynomial-matrix product or stopped-core rate. -/
noncomputable section
namespace NLAPolynomialArrayEvaluationRuntime
open DeterministicSpectralRegularisation
open NLAPolynomialArrayEvaluationProgram NLAPolynomialArrayEvaluationData
open NLAPolynomialArrayEvaluationInvariant NLAPolynomialArrayEvaluationCaller

def clockConstant (M : ℕ) : ℝ := NLAPolynomialMultipointRuntime.clockConstant M+26

theorem clockConstant_positive (M : ℕ) : 0<clockConstant M := by
  have h := NLAPolynomialMultipointRuntime.clockConstant_positive M
  dsimp only [clockConstant]
  linarith

theorem total_clock_bound (M E N m : ℕ) (hM : 0<M) :
    ((E*(NLAPolynomialMultipointExecution.multipointClock (2^M) N m+19*m+34)+14 : ℕ) : ℝ) ≤
      clockConstant M*(E+1 : ℝ)*((Nat.clog 2 (N+m+2) : ℝ)+4)^2*
        (N+m+2 : ℝ)^NLAPolynomialClientRuntime.exponent M := by
  let L : ℝ := ((Nat.clog 2 (N+m+2) : ℝ)+4)^2
  let V : ℝ := (N+m+2 : ℝ)^NLAPolynomialClientRuntime.exponent M
  let T : ℝ := L*V
  have hL : 1 ≤ L := by
    have h : (0:ℝ) ≤ (Nat.clog 2 (N+m+2) : ℝ) := Nat.cast_nonneg _
    dsimp only [L]
    nlinarith
  have hV : 0 ≤ V := by dsimp only [V];positivity
  have hT : 0 ≤ T := by dsimp only [T];positivity
  have hSize : (N+m+2 : ℝ) ≤ T := by
    have h : (N+m+2 : ℝ) ≤ V := by
      simpa only [V,Nat.cast_add,Nat.cast_ofNat] using
        NLAPolynomialClientRuntime.natural_le_power M (N+m+2) (by omega)
    change (N+m+2 : ℝ) ≤ L*V
    nlinarith
  have hC := NLAPolynomialMultipointRuntime.clockConstant_positive M
  have hE : (0:ℝ) ≤ E := Nat.cast_nonneg _
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hFast := NLAPolynomialMultipointRuntime.multipointClock_bound M N m hM
  push_cast at hFast
  change (NLAPolynomialMultipointExecution.multipointClock (2^M) N m : ℝ) ≤
    NLAPolynomialMultipointRuntime.clockConstant M*L*V at hFast
  rw [mul_assoc] at hFast
  have hOverhead : ((19*m+34 : ℕ) : ℝ) ≤ 19*T := by
    push_cast
    nlinarith
  have hRound : ((NLAPolynomialMultipointExecution.multipointClock (2^M) N m+19*m+34 : ℕ) : ℝ) ≤
      (NLAPolynomialMultipointRuntime.clockConstant M+19)*T := by
    push_cast at *
    linarith
  have hExtra : 0 ≤ (7*(E:ℝ)+NLAPolynomialMultipointRuntime.clockConstant M+19)*T := by positivity
  calc
    _ = (E:ℝ)*((NLAPolynomialMultipointExecution.multipointClock (2^M) N m+19*m+34 : ℕ) : ℝ)+14 := by
      push_cast;ring
    _ ≤ (E:ℝ)*((NLAPolynomialMultipointRuntime.clockConstant M+19)*T)+7*T := by
      exact add_le_add (mul_le_mul_of_nonneg_left hRound hE) (by nlinarith)
    _ ≤ clockConstant M*(E+1 : ℝ)*T := by
      dsimp only [clockConstant]
      nlinarith
    _ = clockConstant M*(E+1 : ℝ)*L*V := by dsimp only [T];ring

theorem arrayProgram_in_caller_cost (M : ℕ) (hM : 0<M)
    (before after : Program) (stop : Instruction) (E N m cb ob nb B : ℕ)
    (p : ℕ → Polynomial ℂ) (s : MachineState) (hInputs : Inputs E N m cb ob nb B p s)
    (hpc : s.pc=before.length) (hE : s.indices 0=E) (hN : s.indices 1=N)
    (hm : s.indices 2=m) (hcb : s.indices 15=cb) (hob : s.indices 16=ob)
    (hnb : s.indices 18=nb) (hB : s.indices 17=B) :
    ∃ ticks t, execute (embedProgram before (arrayProgram (2^M)) after stop) ticks s=some t ∧
      (embedProgram before (arrayProgram (2^M)) after stop)[t.pc]?=some stop ∧
      (ticks:ℝ) ≤ clockConstant M*(E+1 : ℝ)*((Nat.clog 2 (N+m+2) : ℝ)+4)^2*
        (N+m+2 : ℝ)^NLAPolynomialClientRuntime.exponent M ∧
      Values t.memory ob E m p ∧ Coefficients t.memory cb E N p ∧
      (∀ z, (z<ob ∨ ob+2*E*m ≤ z) → (z<nb ∨ nb+2*m ≤ z) →
        (z<B ∨ NLAIntegerNodeMultipoint.endAddress (2^M) N m B ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 7020 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have hk : 2 ≤ 2^M := by
    have h := Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ M by omega)
    simpa only [pow_one] using h
  obtain ⟨ticks,t,he,hat,ht,hValues,hCoefficients,hMem,hIdx,hReals⟩ :=
    arrayProgram_in_caller before after stop (2^M) E N m cb ob nb B hk p s hInputs
      hpc hE hN hm hcb hob hnb hB
  refine ⟨ticks,t,he,hat,?_,hValues,hCoefficients,hMem,hIdx,hReals⟩
  exact (show (ticks:ℝ) ≤ (E*(NLAPolynomialMultipointExecution.multipointClock (2^M) N m+19*m+34)+14 : ℕ) by exact_mod_cast ht).trans
    (total_clock_bound M E N m hM)

end NLAPolynomialArrayEvaluationRuntime
