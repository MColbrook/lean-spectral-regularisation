module

public import SpectralRegularisation.Implementation.PolynomialFullGcdMonicFastRootWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdInverseAlgebraWork

@[expose] public section

/-! A composable genuine inverse-row ABI from the existing executed fast
gcd/Bezout program. The full result supplies the source/frontier bound;
neither a Bezout row nor a successful execution is an input witness.
All imported gcd and rate proofs receive zero repeated credit. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryGcdRow
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra NLAComplexPolynomialScale

theorem degree_to_order (m : ℕ) (S D : ℂ[X]) (hDegree : S.natDegree=m)
    (hD : D.degree<(m:WithBot ℕ)) : D.natDegree≤S.natDegree := by
  rw [hDegree]
  by_cases hz : D=0
  · simp [hz]
  · have hnd : D.natDegree<m := by
      exact_mod_cast (show (D.natDegree:WithBot ℕ)<(m:WithBot ℕ) by
        simpa only [degree_eq_natDegree hz] using hD)
    omega

theorem gcd_row_correct (power m sourceS sourceD arena : ℕ) (hPower : 0<power)
    (S D : ℂ[X]) (hS : S.Monic) (hDegree : S.natDegree=m)
    (hD : D.degree<(m:WithBot ℕ)) (hCoprime : IsCoprime S D)
    (s : MachineState) (hpc : s.pc=0)
    (hN : s.indices 2000=m+1) (hM : s.indices 2001=m)
    (hSourceS : s.indices 2002=sourceS) (hSourceD : s.indices 2003=sourceD)
    (hArena : s.indices 2004=arena) (hSBefore : sourceS+2*(m+1)≤arena)
    (hDBefore : sourceD+2*m≤arena)
    (hSWords : ∀ i < m+1,readComplex s.memory sourceS i=S.coeff i)
    (hDWords : ∀ i < m,readComplex s.memory sourceD i=D.coeff i) :
    let T:=partialTransform 0 S D
    let Bpoly:=scaledPolynomial T.b (act T S D).1.leadingCoeff
    ∃ ticks final,execute (NLAPolynomialFullGcdMonicRoot.monicGcdProgram power) ticks s=some final ∧
      Halted (NLAPolynomialFullGcdMonicRoot.monicGcdProgram power) final ∧
      final.indices 0=1 ∧ final.indices 17=4*m+2 ∧
      Bpoly.degree<((4*m+2:ℕ):WithBot ℕ) ∧
      (∀ i < 4*m+2,readComplex final.memory (final.indices 19) i=Bpoly.coeff i) ∧
      S∣D*Bpoly-1 ∧ final.indices 19+2*(4*m+2)=final.indices 18 ∧ arena≤final.indices 18 ∧
      (∀ x,x < arena ∨ final.indices 18≤x → final.memory x=s.memory x) ∧
      (∀ r,16020≤r → final.indices r=s.indices r) ∧
      (∀ r,70≤r → final.registers r=s.registers r) ∧
      (ticks:ℝ)≤NLAPolynomialFullGcdOuterRate.monicClockConstant power*
        ((Nat.clog 2 (4*m+3):ℝ)+1)^3*((4*m+2:ℕ):ℝ)^NLAPolynomialHalfGcdProductGrowth.exponent power := by
  dsimp only
  have hSDegree : S.degree<((m+1:ℕ):WithBot ℕ) := by
    rw [degree_eq_natDegree hS.ne_zero,hDegree]
    exact_mod_cast (Nat.lt_succ_self m)
  obtain ⟨ticks,final,hRun,hHalt,hCount,hDegreeOut,hRow,hGcdWords,hAWords,hBWords,
    hADegree,hBDegree,hBezout,hAAddress,hBAddress,hEnd,hStart,hScale,hMemory,hIndices,hReals,hClock⟩:=
    NLAPolynomialFullGcdMonicFastRoot.monicGcdProgram_with_rate power (m+1) m sourceS sourceD arena
      hPower S D hSDegree hD hS.ne_zero (degree_to_order m S D hDegree hD)
      s hpc hN hM hSourceS hSourceD hArena hSBefore hDBefore hSWords hDWords
  have hGcdOne:=NLAPolynomialFullGcdInverseAlgebra.coprime_gcd_eq_one S D hS.ne_zero hCoprime
  have hCountOne : final.indices 0=1 := by simpa only [hGcdOne,natDegree_one,zero_add] using hCount
  have hSize : 2*((m+1)+m)=4*m+2:=by omega
  have hRows : final.indices 17=4*m+2:=hRow.trans hSize
  have hInverse:= (NLAPolynomialFullGcdInverseAlgebra.computed_inverse S D hS.ne_zero hCoprime).1
  refine ⟨ticks,final,hRun,hHalt,hCountOne,hRows,?_,?_,hInverse,?_,?_,hMemory,hIndices,hReals,?_⟩
  · simpa only [hRows] using hBDegree
  · simpa only [hRows] using hBWords
  · omega
  · omega
  · simpa only [hSize] using hClock

end NLABalancedRecoveryGcdRow
end
