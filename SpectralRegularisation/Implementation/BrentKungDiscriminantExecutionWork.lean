module

public import SpectralRegularisation.Implementation.BrentKungDiscriminantRuntimeWork
public import SpectralRegularisation.Implementation.BrentKungDiscriminantZeroWork

@[expose] public section
noncomputable section
set_option maxRecDepth 10000
namespace NLABrentKungDiscriminantExecution
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungDiscriminantProgram NLABrentKungDiscriminantSetup NLABrentKungDiscriminantDispatch
  NLAGcdPencilReduction NLACriticalResultant

/-- One fixed program takes only the original ordinary p/q coefficients and
computes a scaled discriminant polynomial, including q=0 and stationary gcd
factors. All intermediate polynomials, resultants, scales, layouts and clocks
are derived inside this execution. The real power is analysis only. -/
theorem discriminantProgram_correct (backend : UniformBackend) (n psrc qsrc B : ℕ)
 (p q : Polynomial ℂ) (hp : p.Monic) (hsep : p.Separable) (hDegree : p.natDegree=n)
 (hStrict : q.natDegree<p.natDegree)
 (initial : MachineState) (hpc : initial.pc=0) (inputs : Inputs n psrc qsrc B initial)
 (hPBefore : psrc+2*(n+1)≤B) (hQBefore : qsrc+2*(n+1)≤B)
 (hPWords : ∀ i<n+1,readComplex initial.memory psrc i=p.coeff i)
 (hQWords : ∀ i<n+1,readComplex initial.memory qsrc i=q.coeff i) :
 ∃ (g : Polynomial ℂ) (c : ℂ) (ticks : ℕ) (final : MachineState),c≠0 ∧
 (∀ t,(p-C t*q).discr=c*g.eval t) ∧
 execute (discriminantProgram backend 7) ticks initial=some final ∧ final.pc=address backend 7 20 ∧ Halted (discriminantProgram backend 7) final ∧
 0<final.indices 0 ∧ final.indices 0≤4*n+3 ∧
 B≤final.indices 16 ∧ final.indices 16+2*final.indices 0≤final.indices 17 ∧
 g.degree<(final.indices 0:WithBot ℕ) ∧
 (∀ i<final.indices 0,readComplex final.memory (final.indices 16) i=g.coeff i) ∧
 g.eval 0≠0 ∧ g.natDegree≤2*n-2 ∧
 (∀ x,x<B ∨ final.indices 17≤x → final.memory x=initial.memory x) ∧
 (∀ r,34600≤r → final.indices r=initial.indices r) ∧
 (∀ r,70≤r → final.registers r=initial.registers r) ∧
 (ticks:ℝ)≤NLABrentKungDiscriminantRuntime.clockConstant backend*
   NLABrentKungGeneralRuntime.majorant backend (NLABrentKungDiscriminantRuntime.rateSize n) := by
 obtain ⟨tp,r,heP,hpcP,hInputP,ft,hNF,hNV,hNW,hmP,hiP,hrP,htP⟩:=
   NLABrentKungDiscriminantReductionBound.reduction_phase_with_counts backend n psrc qsrc B p q hp hDegree hStrict
     initial hpc inputs hPBefore hQBefore hPWords hQWords
 have hd : (gcd p q).natDegree≤n := by
   simpa only [hDegree] using natDegree_le_of_dvd (gcd_dvd_left p q) hp.ne_zero
 have hPre:=NLABrentKungDiscriminantRuntime.preprocessing_bound backend n (gcd p q).natDegree
   (r.indices 33102) (r.indices 33104) hd hNF hNV
 have hPre' : (tp:ℝ)≤NLABrentKungPencilReductionRuntime.clockConstant*
   NLABrentKungGeneralRuntime.majorant backend (NLABrentKungDiscriminantRuntime.rateSize n)+7 := by linarith only [htP,hPre]
 have hU : 0<NLABrentKungDiscriminantRuntime.rateSize n := by unfold NLABrentKungDiscriminantRuntime.rateSize;omega
 have hOne:=NLABrentKungGeneralRuntime.majorant_ge_one backend _ hU
 have hBranch:=branch_iff_nonzero p q hp hStrict r (hInputP.degreeValue.trans hDegree.symm) ft.hdegree
 by_cases hq : q=0
 · let start:=dispatchResult backend 7 3 r
   have hDispatch:=dispatch_stationary backend 7 r hpcP (by rw [hBranch];exact fun h=>h hq)
   obtain ⟨c,final,hc,hIdentity,heZ,hPcZ,hhZ,hN,hO,hE,hWords,hmZ,hiZ,hrZ⟩:=
     NLABrentKungDiscriminantZero.zero_phase backend 7 p hp hsep start rfl
   have hGrow : r.indices 33108≤final.indices 17 := by change final.indices 17=r.indices 33108+2 at hE;omega
   refine ⟨1,c,tp+1+14,final,hc,?_,?_,hPcZ,hhZ,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   · simpa only [hq] using hIdentity
   · rw [execute_add,execute_add,heP,Option.bind_some,hDispatch,Option.bind_some,heZ]
   · rw [hN];omega
   · rw [hN];omega
   · exact ft.frontlower.trans hO.symm.le
   · rw [hN,hO,hE]
   · rw [hN];simp
   · intro i hi;exact hWords i (by rwa [hN] at hi)
   · simp
   · simp
   · intro x hx
     have hZ : x<start.indices 33108 ∨ start.indices 33108+2≤x := by
       rcases hx with h|h
       · exact Or.inl (lt_of_lt_of_le h ft.frontlower)
       · exact Or.inr (by rwa [hE] at h)
     exact (hmZ x hZ).trans (hmP x (hx.imp id (fun h=>hGrow.trans h)))
   · intro j hj;exact (hiZ j (by omega)).trans (hiP j hj)
   · intro j hj;exact (hrZ j hj).trans (hrP j hj)
   · have hG:=(NLABrentKungGeneralRuntime.clockConstant_positive backend).le
     have hM:=(NLAPolynomialClientRuntime.multiplicationConstant_positive 7).le
     have hA : 0≤NLABrentKungGeneralRuntime.majorant backend (NLABrentKungDiscriminantRuntime.rateSize n) := by linarith
     have hExtra:=mul_nonneg (show 0≤2*NLABrentKungGeneralRuntime.clockConstant backend+
       2*NLAPolynomialClientRuntime.multiplicationConstant 7 by linarith) hA
     change ((tp+1+14:ℕ):ℝ)≤_
     push_cast
     unfold NLABrentKungDiscriminantRuntime.clockConstant
     nlinarith only [hPre',hOne,hExtra]
 · let start:=dispatchResult backend 7 5 r
   have hDispatch:=dispatch_moving backend 7 r hpcP (hBranch.mpr hq)
   have ftStart : NLABrentKungPencilReductionCritical.FactorTables n psrc qsrc B p q start :=
     NLABrentKungPencilReductionCaller.factorTables_pc n psrc qsrc B (address backend 7 5) p q r ft
   obtain ⟨g,c,count,tm,final,hc,hCount,hCountUpper,hIdentity,heM,hPcM,hhM,hN,hLower,hSpan,hSupport,hWords,hG0,hSharp,hmM,hiM,hrM,htM⟩:=
     NLABrentKungDiscriminantMoving.moving_phase backend n psrc qsrc B p q hp hsep hq hStrict start rfl ftStart
   have hCountN : count≤2*n+2 := by simpa only [hDegree] using hCountUpper
   have hH : (stationaryFactor p q).natDegree≤n:=hd
   have hSplit:=NLAParameterDiscriminantDegree.stationary_moving_natDegree p q hp.ne_zero
   have hF : (movingNumerator p q).natDegree≤n := by rw [hDegree] at hSplit;omega
   have hReduced:=reduced_natDegree_lt p q hp.ne_zero hq hStrict
   have hW : (criticalPolynomial (movingNumerator p q) (movingDenominator p q)).natDegree≤2*n :=
     (NLAParameterDiscriminantDegree.criticalPolynomial_natDegree _ _ hReduced).trans (by omega)
   have hNH : start.indices 33100≤n+1 := by change r.indices 33100≤n+1;rw [ft.hcount];omega
   have hTail:=NLABrentKungDiscriminantRuntime.moving_tail_bound backend n count p q start hNF hNV hNW hNH hW hH hCount hCountN
   have hMoving : (tm:ℝ)≤(2*NLABrentKungGeneralRuntime.clockConstant backend+
     2*NLAPolynomialClientRuntime.multiplicationConstant 7+247)*
       NLABrentKungGeneralRuntime.majorant backend (NLABrentKungDiscriminantRuntime.rateSize n) := htM.trans hTail
   have hGrow : r.indices 33108≤final.indices 17 := by change r.indices 33108≤final.indices 16 at hLower;omega
   refine ⟨g,c,tp+1+tm,final,hc,hIdentity,?_,hPcM,hhM,?_,?_,?_,hSpan,?_,?_,hG0,?_,?_,?_,?_,?_⟩
   · rw [execute_add,execute_add,heP,Option.bind_some,hDispatch,Option.bind_some,heM]
   · rw [hN];omega
   · rw [hN];omega
   · exact ft.frontlower.trans hLower
   · simpa only [hN] using hSupport
   · simpa only [hN] using hWords
   · simpa only [hDegree] using hSharp
   · intro x hx
     exact (hmM x (hx.imp (fun h=>lt_of_lt_of_le h ft.frontlower) id)).trans
       (hmP x (hx.imp id (fun h=>hGrow.trans h)))
   · intro j hj;exact (hiM j (by omega)).trans (hiP j hj)
   · intro j hj;exact (hrM j hj).trans (hrP j hj)
   · change ((tp+1+tm:ℕ):ℝ)≤_
     push_cast
     unfold NLABrentKungDiscriminantRuntime.clockConstant
     nlinarith only [hPre',hMoving,hOne]

end NLABrentKungDiscriminantExecution
