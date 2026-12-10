module

public import SpectralRegularisation.Implementation.BrentKungPencilReductionCriticalWork
public import SpectralRegularisation.Implementation.BrentKungPencilAlgebraWork

@[expose] public section
noncomputable section
namespace NLABrentKungPencilReductionExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
  NLABrentKungPencilReductionProgram NLABrentKungPencilReductionSetup
  NLABrentKungPencilReductionNumerator NLABrentKungPencilReductionDenominator
  NLABrentKungPencilReductionCritical

def setupCost (power : ℕ) : ℕ := gcdAssignments.length+numeratorAssignments.length+
 (denominatorAssignments power).length+(criticalAssignments power).length+returnAssignments.length+9

def prefixClock (power n d : ℕ) : ℝ :=
 NLABrentKungPencilReductionGcdCall.gcdClock power n+
 2*(NLABrentKungPencilReductionDivisionCall.divisionClock power (n+1) (d+1) d:ℕ)+setupCost power

/-- One fixed program from the original p/q coefficient arrays computes all
four polynomial tables. No gcd, quotient, critical polynomial, allocation,
intermediate table, child trace or clock is supplied to this endpoint. -/
theorem reductionProgram_correct (power n psrc qsrc B : ℕ) (hPower : 0<power)
 (p q : Polynomial ℂ) (hp : p.Monic) (hDegree : p.natDegree=n)
 (hStrict : q.natDegree<p.natDegree)
 (initial : MachineState) (hpc : initial.pc=0) (hInputs : Inputs n psrc qsrc B initial)
 (hPBefore : psrc+2*(n+1)≤B) (hQBefore : qsrc+2*(n+1)≤B)
 (hPW : ∀ i<n+1,readComplex initial.memory psrc i=p.coeff i)
 (hQW : ∀ i<n+1,readComplex initial.memory qsrc i=q.coeff i) :
 ∃ ticks final,execute (reductionProgram power) ticks initial=some final ∧ Halted (reductionProgram power) final ∧
 final.pc=address power 9 ∧ FactorTables n psrc qsrc B p q final ∧
 final.indices 33102<2*(n+1) ∧ final.indices 33104<2*(n+1) ∧
 (∀ x,x<B ∨ final.indices 33108≤x → final.memory x=initial.memory x) ∧
 (∀ r,33200≤r → final.indices r=initial.indices r) ∧
 (∀ r,70≤r → final.registers r=initial.registers r) ∧
 (ticks:ℝ)≤prefixClock power n (gcd p q).natDegree+
   (NLABrentKungCriticalProgram.criticalClock (2^power) (final.indices 33102) (final.indices 33104):ℕ) := by
 have hqn : q.natDegree≤n := by omega
 have hq : q.degree<((n+1:ℕ):WithBot ℕ) :=
   degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hqn)
 obtain ⟨tn,a,en,pca,nr,hNF,mn,ni,nrframe,cn⟩:=numerator_prefix power n psrc qsrc B hPower p q hp hDegree hq
   hStrict.le initial hpc hInputs hPBefore hQBefore hPW hQW
 have hQWa : ∀ i<n+1,readComplex a.memory qsrc i=q.coeff i := by
   intro i hi
   rw [NLAPolynomialPadCopy.readComplex_congr qsrc i
     (mn _ (Or.inl (by omega))) (mn _ (Or.inl (by omega)))]
   exact hQW i hi
 obtain ⟨td,b,ed,pcb,cr,hNFb,hGrowD,hNV,md,di,dr,cd⟩:=
   denominator_phase power n psrc qsrc B hPower p q hp hDegree hq hQBefore a pca nr hQWa
 obtain ⟨tc,final,ec,hh,hpcF,tables,hNFc,hNVc,hGrowC,mc,ci,creal,cc⟩:=
   critical_phase power n psrc qsrc B hPower p q b pcb cr
 refine ⟨tn+td+tc,final,?_,hh,hpcF,tables,?_,?_,?_,?_,?_,?_⟩
 · rw [execute_add,execute_add,en,Option.bind_some,ed,Option.bind_some,ec]
 · rw [hNFc,hNFb];exact hNF
 · rw [hNVc];exact hNV
 · intro x hx
   have hxC : x<B ∨ final.indices 33108≤x := hx
   have hxD : x<B ∨ b.indices 33112≤x := hx.imp id (fun h=>hGrowC.trans h)
   have hxN : x<B ∨ a.indices 33111≤x := hx.imp id (fun h=>hGrowD.trans (hGrowC.trans h))
   rw [mc x hxC,md x hxD,mn x hxN]
 · intro r hr;exact (ci r hr).trans ((di r hr).trans (ni r hr))
 · intro r hr;exact (creal r hr).trans ((dr r hr).trans (nrframe r hr))
 · have cdR : (td:ℝ)≤(NLABrentKungPencilReductionDivisionCall.divisionClock power (n+1)
       ((gcd p q).natDegree+1) (gcd p q).natDegree:ℕ)+1+((criticalAssignments power).length:ℕ)+1 := by exact_mod_cast cd
   have ccR : (tc:ℝ)≤(NLABrentKungCriticalProgram.criticalClock (2^power) (b.indices 33102) (b.indices 33104):ℕ)+
       1+(returnAssignments.length:ℕ)+1 := by exact_mod_cast cc
   rw [hNFc,hNVc]
   dsimp only [prefixClock,setupCost]
   push_cast at cn cdR ccR ⊢
   linarith

theorem derived_critical_nonzero (p q : Polynomial ℂ) (hp : p.Monic) (hq : q≠0)
 (hDegree : q.natDegree<p.natDegree) :
 (p/gcd p q).derivative*(q/gcd p q)-(p/gcd p q)*(q/gcd p q).derivative≠0 := by
 simpa only [NLACriticalResultant.criticalPolynomial,NLAGcdPencilReduction.movingNumerator,
   NLAGcdPencilReduction.movingDenominator,NLAGcdPencilReduction.stationaryFactor] using
   NLABrentKungPencilAlgebra.reduced_critical_nonzero p q hp.ne_zero hq hDegree

end NLABrentKungPencilReductionExecution
