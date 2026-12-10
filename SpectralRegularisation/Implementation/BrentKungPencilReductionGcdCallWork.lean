module

public import SpectralRegularisation.Implementation.BrentKungPencilReductionSetupWork

@[expose] public section
noncomputable section
namespace NLABrentKungPencilReductionGcdCall
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
 NLABrentKungPencilReductionProgram NLABrentKungPencilReductionSetup

def gcdClock (power n : ℕ) : ℝ :=
 NLAPolynomialFullGcdOuterRate.monicClockConstant power*
   ((Nat.clog 2 (2*((n+1)+(n+1))+1):ℝ)+1)^3*
   ((2*((n+1)+(n+1)):ℕ):ℝ)^(1+(power:ℝ)⁻¹)

theorem gcd_trace (power n psrc qsrc B : ℕ) (hPower : 0<power)
 (p q : Polynomial ℂ) (hp : p.Monic) (hDegree : p.natDegree=n)
 (hq : q.degree<((n+1 : ℕ):WithBot ℕ)) (hOrder : q.natDegree≤p.natDegree)
 (s : MachineState) (hpc : s.pc=address power 1)
 (hN : s.indices 2000=n+1) (hM : s.indices 2001=n+1)
 (hP : s.indices 2002=psrc) (hQ : s.indices 2003=qsrc) (hB : s.indices 2004=B)
 (hPBefore : psrc+2*(n+1)≤B) (hQBefore : qsrc+2*(n+1)≤B)
 (hPW : ∀ i<n+1,readComplex s.memory psrc i=p.coeff i)
 (hQW : ∀ i<n+1,readComplex s.memory qsrc i=q.coeff i) :
 ∃ ticks final,execute (reductionProgram power) ticks s=some final ∧ final.pc=address power 2 ∧
 final.indices 0=(gcd p q).natDegree+1 ∧ final.indices 1=(gcd p q).natDegree ∧
 (∀ i<(gcd p q).natDegree+1,readComplex final.memory (final.indices 15) i=(gcd p q).coeff i) ∧
 (gcd p q).Monic ∧ final.indices 15+2*((gcd p q).natDegree+1)≤final.indices 18 ∧ B≤final.indices 15 ∧
 (∀ x,x<B ∨ final.indices 18≤x → final.memory x=s.memory x) ∧
 (∀ r,16020≤r → final.indices r=s.indices r) ∧
 (∀ r,70≤r → final.registers r=s.registers r) ∧ (ticks:ℝ)≤gcdClock power n+1 := by
 have hpSupport : p.degree<((n+1 : ℕ):WithBot ℕ) := by
   rw [degree_eq_natDegree hp.ne_zero,hDegree]
   exact_mod_cast Nat.lt_succ_self n
 obtain ⟨t,result,he,hh,h0,h1,hCap,hG,hA,hBRow,hAd,hBd,hBezout,hAP,hBP,hEnd,hLower,
   hWeight,hMem,hIndices,hReals,hClock⟩:=
   NLAPolynomialFullGcdMonicFastRoot.monicGcdProgram_with_rate power (n+1) (n+1) psrc qsrc B hPower
     p q hpSupport hq hp.ne_zero hOrder {s with pc:=0} rfl hN hM hP hQ hB hPBefore hQBefore hPW hQW
 have hDegreeBound : (gcd p q).natDegree≤n := by
   rw [←hDegree]
   exact Polynomial.natDegree_le_of_dvd (gcd_dvd_left p q) hp.ne_zero
 have hSpan : result.indices 15+2*((gcd p q).natDegree+1)≤result.indices 18 := by
   rw [hEnd,hCap];omega
 have hWords : ∀ i<(gcd p q).natDegree+1,readComplex result.memory (result.indices 15) i=(gcd p q).coeff i := by
   intro i hi;exact hG i (by rwa [h0])
 refine ⟨t+1,callResult power 1 2 result,
   execute_call power 1 2 (NLAPolynomialFullGcdMonicRoot.monicGcdProgram power) (by decide) rfl s result hpc t he hh,
   rfl,h0,h1,hWords,NLAGcdPencilReduction.stationaryFactor_monic p q hp.ne_zero,hSpan,hLower,hMem,hIndices,hReals,?_⟩
 have hBound : (t:ℝ)≤gcdClock power n:=hClock
 push_cast;linarith

end NLABrentKungPencilReductionGcdCall
