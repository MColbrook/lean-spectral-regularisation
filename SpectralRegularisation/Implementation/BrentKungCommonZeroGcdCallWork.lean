module

public import SpectralRegularisation.Implementation.BrentKungCommonZeroReductionWork
public import SpectralRegularisation.Implementation.BrentKungInverseRepresentativeCostWork

@[expose] public section

noncomputable section
namespace NLABrentKungCommonZeroGcdCall
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungCommonZeroProgram NLABrentKungCommonZeroAlgebra

theorem gcd_trace (power e dbase rbase arena : ℕ) (hPower : 0 < power)
    (D f : Polynomial ℂ) (hD : D.Monic) (hDegree : D.natDegree=e)
    (s : MachineState) (hpc : s.pc=address power 3)
    (hN : s.indices 2000=e+1) (hR : s.indices 2001=e)
    (hDBase : s.indices 2002=dbase) (hRBase : s.indices 2003=rbase) (hArena : s.indices 2004=arena)
    (hDBefore : dbase+2*(e+1) ≤ arena) (hRBefore : rbase+2*e ≤ arena)
    (hDWords : ∀ i < e+1,readComplex s.memory dbase i=D.coeff i)
    (hRWords : ∀ i < e,readComplex s.memory rbase i=(f%D).coeff i) :
    ∃ ticks final,execute (commonZeroProgram power) ticks s=some final ∧
      final.pc=address power 4 ∧ final.indices 0=(commonGcd D f).natDegree+1 ∧
      (∀ i < (commonGcd D f).natDegree+1,
        readComplex final.memory (final.indices 15) i=(commonGcd D f).coeff i) ∧
      arena ≤ final.indices 15 ∧
      final.indices 15+2*((commonGcd D f).natDegree+1) ≤ final.indices 18 ∧
      (∀ x,x < arena ∨ final.indices 18 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,16020 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,70 ≤ i → final.registers i=s.registers i) ∧
      (ticks : ℝ) ≤ NLABrentKungInverseRepresentativeCost.gcdClock power e+1 := by
  have hSupport : D.degree < ((e+1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hD.ne_zero,hDegree]
    exact_mod_cast Nat.lt_succ_self e
  have hRemSupport : (f%D).degree < (e : WithBot ℕ) := by
    simpa only [degree_eq_natDegree hD.ne_zero,hDegree] using degree_mod_lt f hD.ne_zero
  have hOrder : (f%D).natDegree ≤ D.natDegree := by
    by_cases hr : f%D=0
    · simp [hr]
    · rw [degree_eq_natDegree hr] at hRemSupport
      have hn : (f%D).natDegree < e := by exact_mod_cast hRemSupport
      omega
  obtain ⟨ticks,result,hr,hh,h0,h1,hCap,hG,hA,hB,hAd,hBd,hBezout,hAP,hBP,hEnd,hLower,
      hWeight,hMem,hIndices,hReals,hClock⟩:=
    NLAPolynomialFullGcdMonicFastRoot.monicGcdProgram_with_rate power (e+1) e dbase rbase arena
      hPower D (f%D) hSupport hRemSupport hD.ne_zero hOrder {s with pc:=0} rfl
      hN hR hDBase hRBase hArena hDBefore hRBefore hDWords hRWords
  have h0' : result.indices 0=(commonGcd D f).natDegree+1 := h0
  have hG' : ∀ i < (commonGcd D f).natDegree+1,
      readComplex result.memory (result.indices 15) i=(commonGcd D f).coeff i := by
    intro i hi
    exact hG i (by rwa [h0'])
  have hDegreeG : (commonGcd D f).natDegree ≤ e := by
    rw [←hDegree]
    exact natDegree_le_of_dvd (gcd_dvd_left D (f%D)) hD.ne_zero
  have hSpan : result.indices 15+2*((commonGcd D f).natDegree+1) ≤ result.indices 18 := by
    rw [hEnd,hCap]
    omega
  refine ⟨ticks+1,callResult power 3 4 result,
    execute_call power 3 4 (NLAPolynomialFullGcdMonicRoot.monicGcdProgram power)
      (by decide) rfl s result hpc ticks hr hh,rfl,h0',hG',hLower,hSpan,hMem,hIndices,hReals,?_⟩
  have hBound : (ticks : ℝ) ≤ NLABrentKungInverseRepresentativeCost.gcdClock power e := hClock
  push_cast
  linarith

end NLABrentKungCommonZeroGcdCall
end
