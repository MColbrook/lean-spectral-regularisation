module

public import SpectralRegularisation.Implementation.BrentKungRawSaturationPowerCallWork
public import SpectralRegularisation.Implementation.BrentKungInverseRepresentativeCostWork

@[expose] public section

noncomputable section
set_option maxRecDepth 32768
namespace NLABrentKungRawSaturationGcdCall
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungRawSaturationProgram NLABrentKungRawSaturationAlgebra NLABrentKungRawPowerGeometry

/-- The gcd divisor is computed from the actual saturation residue. The
retained Bezout rows are unused; no supplied divisor or gcd certificate occurs. -/
theorem gcd_trace (power B pb arena : ℕ) (hPower : 0 < power)
    (W v : Polynomial ℂ) (hW : W≠0)
    (s : MachineState) (hpc : s.pc=address power 3)
    (hN : s.indices 2000=W.natDegree+1) (hR : s.indices 2001=W.natDegree)
    (hMBase : s.indices 2002=B) (hRBase : s.indices 2003=pb) (hArena : s.indices 2004=arena)
    (hMBefore : B+2*(W.natDegree+1) ≤ arena) (hRBefore : pb+2*W.natDegree ≤ arena)
    (hMWords : ∀ i < W.natDegree+1,readComplex s.memory B i=(normalizedModulus W).coeff i)
    (hRWords : ∀ i < W.natDegree,readComplex s.memory pb i=
      (v^(W.natDegree+1)%normalizedModulus W).coeff i) :
    ∃ ticks final,execute (saturationProgram power) ticks s=some final ∧
      final.pc=address power 4 ∧ final.indices 0=(computedDivisor W v).natDegree+1 ∧
      final.indices 17=2*((W.natDegree+1)+W.natDegree) ∧
      (∀ i < (computedDivisor W v).natDegree+1,
        readComplex final.memory (final.indices 15) i=(computedDivisor W v).coeff i) ∧
      (computedDivisor W v).Monic ∧
      final.indices 15+2*((computedDivisor W v).natDegree+1) ≤ final.indices 18 ∧
      arena ≤ final.indices 15 ∧
      (∀ x,x < arena ∨ final.indices 18 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,16020 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=s.registers i) ∧
      (ticks : ℝ) ≤ NLABrentKungInverseRepresentativeCost.gcdClock power W.natDegree+1 := by
  have hMonic := normalizedModulus_monic W hW
  have hDegree := normalizedModulus_natDegree W hW
  have hSupport : (normalizedModulus W).degree < ((W.natDegree+1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hMonic.ne_zero,hDegree]
    exact_mod_cast Nat.lt_succ_self W.natDegree
  have hRemSupport : (v^(W.natDegree+1)%normalizedModulus W).degree < (W.natDegree : WithBot ℕ) := by
    have h:=degree_mod_lt (v^(W.natDegree+1)) hMonic.ne_zero
    simpa only [degree_eq_natDegree hMonic.ne_zero,hDegree] using h
  have hOrder : (v^(W.natDegree+1)%normalizedModulus W).natDegree ≤ (normalizedModulus W).natDegree := by
    by_cases hr : v^(W.natDegree+1)%normalizedModulus W=0
    · simp [hr]
    · rw [degree_eq_natDegree hr] at hRemSupport
      have hn : (v^(W.natDegree+1)%normalizedModulus W).natDegree < W.natDegree := by exact_mod_cast hRemSupport
      omega
  obtain ⟨ticks,result,hr,hh,h0,h1,hCap,hG,hA,hB,hAd,hBd,hBezout,hAP,hBP,hEnd,hLower,
      hWeight,hMem,hIndices,hReals,hClock⟩:=
    NLAPolynomialFullGcdMonicFastRoot.monicGcdProgram_with_rate power (W.natDegree+1) W.natDegree B pb arena
      hPower (normalizedModulus W) (v^(W.natDegree+1)%normalizedModulus W) hSupport hRemSupport
      hMonic.ne_zero hOrder {s with pc:=0} rfl hN hR hMBase hRBase hArena hMBefore hRBefore hMWords hRWords
  have h0' : result.indices 0=(computedDivisor W v).natDegree+1 := h0
  have hG' : ∀ i < (computedDivisor W v).natDegree+1,
      readComplex result.memory (result.indices 15) i=(computedDivisor W v).coeff i := by
    intro i hi
    exact hG i (by rwa [h0'])
  have hD := computed_degrees W v hW
  have hSpan : result.indices 15+2*((computedDivisor W v).natDegree+1) ≤ result.indices 18 := by
    rw [hEnd,hCap]
    omega
  refine ⟨ticks+1,callResult power 3 4 result,
    execute_call power 3 4 (NLAPolynomialFullGcdMonicRoot.monicGcdProgram power)
      (by decide) rfl s result hpc ticks hr hh,rfl,h0',hCap,hG',computedDivisor_monic W v hW,
      hSpan,hLower,hMem,hIndices,hReals,?_⟩
  have hBound : (ticks : ℝ) ≤ NLABrentKungInverseRepresentativeCost.gcdClock power W.natDegree := hClock
  push_cast
  linarith

end NLABrentKungRawSaturationGcdCall
end
