module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdRawFrontExecutionWork

@[expose] public section

/-! The allocation/encoder bound is computed polynomially from raw counts.
The final clock has no dependence on arbitrary initial metadata or absolute
addresses. Constants depend only on the fixed code parameter power. -/

noncomputable section
namespace NLAPolynomialHalfGcdRawFrontRate
open DeterministicSpectralRegularisation Polynomial
open NLAPolynomialHalfGcdRawFrontProgram NLAPolynomialHalfGcdRawFrontAllocation
open NLAPolynomialHalfGcdRawFrontExecution
open NLAPolynomialHalfGcdProductGrowth NLAPolynomialHalfGcdNodeGrowth

def rawRateConstant (power : ℕ) : ℝ :=
  rateConstant power*((Nat.clog 2 (10000*(2^power+1)+3):ℝ)+4)^2+213

theorem rawRateConstant_positive (power : ℕ) : 0 < rawRateConstant power := by
  have := rateConstant_positive power
  unfold rawRateConstant
  positivity

theorem allocation_log_bound (radix N M : ℕ) (f : Polynomial ℂ)
    (hCount : f.natDegree+1 ≤ N) :
    Nat.clog 2 (allocatedBound radix N M f+1) ≤
      Nat.clog 2 (10000*(radix+1)+3)+2*Nat.clog 2 (N+M+1) := by
  let T := N+M
  let C := 10000*(radix+1)
  let L := Nat.clog 2 (T+1)
  let D := Nat.clog 2 (C+3)
  have count : f.natDegree+1 ≤ T+1 := by dsimp [T];omega
  have sq : (f.natDegree+1)^2 ≤ (T+1)^2 := by nlinarith
  have multiplied := Nat.mul_le_mul_left C sq
  have bound : allocatedBound radix N M f+1 ≤ (C+3)*(T+1)^2 := by
    change 2*T+C*(f.natDegree+1)^2+1 ≤ (C+3)*(T+1)^2
    nlinarith
  have tPow : T+1 ≤ 2^L := Nat.le_pow_clog (by decide) _
  have cPow : C+3 ≤ 2^D := Nat.le_pow_clog (by decide) _
  have squares : (T+1)^2 ≤ (2^L)^2 := by nlinarith
  have products := Nat.mul_le_mul cPow squares
  have power : (C+3)*(T+1)^2 ≤ 2^(D+2*L) := by
    calc
      _ ≤ 2^D*(2^L)^2 := products
      _ = _ := by rw [pow_add,←pow_mul,Nat.mul_comm L 2]
  exact (Nat.clog_le_iff_le_pow (by decide)).2 (bound.trans power)

theorem logWidth_raw_bound (power N M : ℕ) (f : Polynomial ℂ)
    (hCount : f.natDegree+1 ≤ N) :
    logWidth (allocatedBound (2^power) N M f) (f.natDegree+1) ≤
      ((Nat.clog 2 (10000*(2^power+1)+3):ℝ)+4)*((Nat.clog 2 (N+M+1):ℝ)+1) := by
  have logP := Nat.clog_mono (by decide : 1 < 2) (by decide : 2 ≤ 2)
    (show f.natDegree+1+1 ≤ N+M+1 by omega)
  have logB := allocation_log_bound (2^power) N M f hCount
  have p : (Nat.clog 2 (f.natDegree+1+1):ℝ) ≤ Nat.clog 2 (N+M+1) := by exact_mod_cast logP
  have b : (Nat.clog 2 (allocatedBound (2^power) N M f+1):ℝ) ≤
      (Nat.clog 2 (10000*(2^power+1)+3):ℝ)+2*(Nat.clog 2 (N+M+1):ℝ) := by exact_mod_cast logB
  have dl : (0:ℝ) ≤ Nat.clog 2 (10000*(2^power+1)+3) := by positivity
  have ll : (0:ℝ) ≤ Nat.clog 2 (N+M+1) := by positivity
  unfold logWidth
  nlinarith

theorem frontend_fast_correct (power N M sourceF sourceG arena : ℕ) (hPower : 0 < power)
    (f g : Polynomial ℂ) (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 2000 = N) (hM : initial.indices 2001 = M)
    (hF : initial.indices 2002 = sourceF) (hG : initial.indices 2003 = sourceG)
    (hA : initial.indices 2004 = arena)
    (hFBefore : sourceF+2*N ≤ arena) (hGBefore : sourceG+2*M ≤ arena)
    (hFWords : ∀ i < N,NLAPolynomialDegree.readComplex initial.memory sourceF i = f.coeff i)
    (hGWords : ∀ i < M,NLAPolynomialDegree.readComplex initial.memory sourceG i = g.coeff i) :
    ∃ ticks final,execute (frontendProgram (2^power)) ticks initial = some final ∧
      Halted (frontendProgram (2^power)) final ∧ FrontOutput power N M arena f g initial final ∧
      (ticks:ℝ) ≤ rawRateConstant power*((Nat.clog 2 (N+M+1):ℝ)+1)^2*((N+M:ℕ):ℝ)^exponent power := by
  obtain ⟨ticks,final,execution,halted,out,cost⟩ := frontend_correct power N M sourceF sourceG arena hPower
    f g hf hg hNonzero hOrder initial hpc hN hM hF hG hA hFBefore hGBefore hFWords hGWords
  have count : f.natDegree+1 ≤ N := by
    rw [degree_eq_natDegree hNonzero] at hf
    exact_mod_cast hf
  have tPos : 0 < N+M := by omega
  have exponentOne := exponent_ge_one power
  have pT : ((f.natDegree+1:ℕ):ℝ) ≤ ((N+M:ℕ):ℝ) := by exact_mod_cast (show f.natDegree+1 ≤ N+M by omega)
  have tOne : (1:ℝ) ≤ ((N+M:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ N+M by omega)
  have powers := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ ((f.natDegree+1:ℕ):ℝ)) pT (by linarith : 0 ≤ exponent power)
  have powerOne := Real.one_le_rpow tOne (by linarith : 0 ≤ exponent power)
  have linearPower : ((N+M:ℕ):ℝ) ≤ ((N+M:ℕ):ℝ)^exponent power := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le tOne exponentOne
  have logBound := logWidth_raw_bound power N M f count
  have cPos := rateConstant_positive power
  have lPos : (0:ℝ) ≤ Nat.clog 2 (N+M+1) := by positivity
  have dPos : (0:ℝ) ≤ Nat.clog 2 (10000*(2^power+1)+3) := by positivity
  have term : rateConstant power*(logWidth (allocatedBound (2^power) N M f) (f.natDegree+1))^2*
      ((f.natDegree+1:ℕ):ℝ)^exponent power ≤
      rateConstant power*(((Nat.clog 2 (10000*(2^power+1)+3):ℝ)+4)*((Nat.clog 2 (N+M+1):ℝ)+1))^2*
      ((N+M:ℕ):ℝ)^exponent power := by
    gcongr
    exact (logWidth_positive _ _).le
  have overhead : 31*((N+M:ℕ):ℝ)+182 ≤ 213*((Nat.clog 2 (N+M+1):ℝ)+1)^2*((N+M:ℕ):ℝ)^exponent power := by
    have first : 31*((N+M:ℕ):ℝ)+182 ≤ 213*((N+M:ℕ):ℝ)^exponent power := by linarith
    have sqOne : (1:ℝ) ≤ ((Nat.clog 2 (N+M+1):ℝ)+1)^2 := by nlinarith
    have enlarged := mul_le_mul_of_nonneg_right sqOne
      (show (0:ℝ) ≤ 213*((N+M:ℕ):ℝ)^exponent power by positivity)
    exact first.trans (by nlinarith only [enlarged])
  refine ⟨ticks,final,execution,halted,out,?_⟩
  have cost' : (ticks:ℝ) ≤ rateConstant power*(logWidth (allocatedBound (2^power) N M f) (f.natDegree+1))^2*
      ((f.natDegree+1:ℕ):ℝ)^exponent power+31*((N+M:ℕ):ℝ)+182 := by
    simpa only [Nat.cast_add] using cost
  calc
    _ ≤ rateConstant power*(((Nat.clog 2 (10000*(2^power+1)+3):ℝ)+4)*((Nat.clog 2 (N+M+1):ℝ)+1))^2*
        ((N+M:ℕ):ℝ)^exponent power+213*((Nat.clog 2 (N+M+1):ℝ)+1)^2*((N+M:ℕ):ℝ)^exponent power := by linarith only [cost',term,overhead]
    _ = _ := by unfold rawRateConstant;ring

end NLAPolynomialHalfGcdRawFrontRate
end
