module

public import SpectralRegularisation.Implementation.PolynomialFullGcdHalfRoundRateWork

@[expose] public section

/-! Actual ordinary-input half round with the concrete Toom term absorbed
into its uniform raw-size fast rate. This is not a full-GCD loop theorem. -/

noncomputable section
namespace NLAPolynomialFullGcdHalfRoundFast
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra NLAPolynomialFullGcdStep
open NLAPolynomialHalfGcdRawFrontAllocation NLAPolynomialHalfGcdRawFrontRate NLAPolynomialHalfGcdProductGrowth
open NLAPolynomialFullGcdHalfRoundProgram NLAPolynomialFullGcdHalfRoundExecution NLAPolynomialFullGcdHalfRoundRate
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)

theorem halfRoundProgram_fast_correct (power N M sourceF sourceG arena : ℕ) (hPower : 0 < power)
    (f g : Polynomial ℂ) (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 2000 = N) (hM : initial.indices 2001 = M)
    (hF : initial.indices 2002 = sourceF) (hG : initial.indices 2003 = sourceG)
    (hA : initial.indices 2004 = arena)
    (hFBefore : sourceF+2*N ≤ arena) (hGBefore : sourceG+2*M ≤ arena)
    (hFWords : ∀ i < N,readComplex initial.memory sourceF i = f.coeff i)
    (hGWords : ∀ i < M,readComplex initial.memory sourceG i = g.coeff i) :
    let P := f.natDegree+1
    let E := arena+allocatedBound (2^power) N M f+39*P
    let stride := (4+67*(2^power))*P
    let C := (halfPair f g).1
    let D := (halfPair f g).2
    ∃ ticks final,execute (halfRoundProgram power) ticks initial = some final ∧ Halted (halfRoundProgram power) final ∧
      final.indices 0 = C.natDegree+1 ∧ final.indices 1 = (if D = 0 then 0 else D.natDegree+1) ∧
      final.indices 0 ≤ P ∧ final.indices 1 ≤ P/2 ∧
      final.indices 15 = E+12*P ∧ final.indices 16 = E+12*P+2*stride ∧ final.indices 17 = E+12*P+4*stride ∧
      (∀ i < final.indices 0,readComplex final.memory (final.indices 15) i = C.coeff i) ∧
      (∀ i < final.indices 1,readComplex final.memory (final.indices 16) i = D.coeff i) ∧
      0 < final.indices 19 ∧ final.indices 19 ≤ P ∧ final.indices 18+8*final.indices 19 ≤ E ∧
      TransformWords final.memory (final.indices 18) (final.indices 19) (halfTransform f g) ∧
      (∀ j < 4,(NLAPolynomialMatrixJoin.entry (halfTransform f g) j).degree < (final.indices 19 : WithBot ℕ)) ∧
      word final 48 49 = NLAPolynomialResultantPrefix.prefixWeight (P/2) f g ∧
      determinant (halfTransform f g) = Polynomial.C (word final 52 53) ∧
      (∀ x,x < arena ∨ final.indices 17 ≤ x → final.memory x = initial.memory x) ∧
      (∀ i,12030 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i,54 ≤ i → final.registers i = initial.registers i) ∧
      (ticks:ℝ) ≤ halfRoundRateConstant power*((Nat.clog 2 (N+M+1):ℝ)+1)^2*((N+M:ℕ):ℝ)^exponent power := by
  obtain ⟨ticks,final,execution,halted,c0,c1,b0,b1,p15,p16,p17,wC,wD,tPos,tLE,before,Twords,support,weight,det,mem,ix,re,cost⟩ :=
    halfRoundProgram_correct power N M sourceF sourceG arena hPower f g hf hg hNonzero hOrder initial hpc
      hN hM hF hG hA hFBefore hGBefore hFWords hGWords
  have pN : f.natDegree+1 ≤ N := by
    rw [degree_eq_natDegree hNonzero] at hf
    exact_mod_cast hf
  let L : ℝ := (Nat.clog 2 (N+M+1):ℝ)+1
  let R : ℝ := ((N+M:ℕ):ℝ)^exponent power
  let E : ℝ := 4*productBase power+694
  have rPos : 0 ≤ R := Real.rpow_nonneg (by positivity) _
  have ePos : 0 ≤ E := by dsimp [E];have := productBase_positive power;positivity
  have sqOne : (1:ℝ) ≤ L^2 := by
    have lPos : (0:ℝ) ≤ Nat.clog 2 (N+M+1) := by positivity
    dsimp [L]
    nlinarith
  have extra := extra_clock_bound power (f.natDegree+1) (N+M) hPower (by omega) (by omega)
  have lifted : ((4*NLAToomRootExecution.rootClock (2^power) (f.natDegree+1)+250*(f.natDegree+1)+444:ℕ):ℝ) ≤ E*L^2*R := by
    calc
      _ ≤ E*R := extra
      _ = 1*(E*R) := by ring
      _ ≤ L^2*(E*R) := mul_le_mul_of_nonneg_right sqOne (mul_nonneg ePos rPos)
      _ = E*L^2*R := by ring
  refine ⟨ticks,final,execution,halted,c0,c1,b0,b1,p15,p16,p17,wC,wD,tPos,tLE,before,Twords,support,weight,det,mem,ix,re,?_⟩
  change (ticks:ℝ) ≤ halfRoundRateConstant power*L^2*R
  calc
    _ ≤ rawRateConstant power*L^2*R+E*L^2*R := by linarith only [cost,lifted]
    _ = _ := by unfold halfRoundRateConstant;dsimp [E];ring

end NLAPolynomialFullGcdHalfRoundFast
end
