module

public import SpectralRegularisation.Implementation.BrentKungPencilReductionNumeratorWork

@[expose] public section
noncomputable section
namespace NLABrentKungPencilReductionDenominator
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
  NLABrentKungPencilReductionProgram NLABrentKungPencilReductionSetup
  NLABrentKungPencilReductionNumerator

structure CriticalReady (n psrc qsrc B : ℕ) (p q : Polynomial ℂ) (s : MachineState) : Prop where
 inputs : Inputs n psrc qsrc B s
 count : s.indices 33120=n+1
 hcount : s.indices 33100=(gcd p q).natDegree+1
 hdegree : s.indices 33109=(gcd p q).natDegree
 hmonic : (gcd p q).Monic
 hwords : ∀ i<(gcd p q).natDegree+1,readComplex s.memory (s.indices 33101) i=(gcd p q).coeff i
 hspan : s.indices 33101+2*((gcd p q).natDegree+1)≤s.indices 33112
 fpositive : 0<s.indices 33102
 fsupport : (p/gcd p q).degree<(s.indices 33102:WithBot ℕ)
 fwords : ∀ i<s.indices 33102,readComplex s.memory (s.indices 33103) i=(p/gcd p q).coeff i
 fspan : s.indices 33103+2*s.indices 33102≤s.indices 33112
 vpositive : 0<s.indices 33104
 vsupport : (q/gcd p q).degree<(s.indices 33104:WithBot ℕ)
 vwords : ∀ i<s.indices 33104,readComplex s.memory (s.indices 33105) i=(q/gcd p q).coeff i
 vspan : s.indices 33105+2*s.indices 33104≤s.indices 33112
 frontlower : B≤s.indices 33112
 criticalNF : s.indices 31000=s.indices 33102
 criticalNV : s.indices 31001=s.indices 33104
 criticalF : s.indices 31002=s.indices 33103
 criticalV : s.indices 31003=s.indices 33105
 criticalB : s.indices 31004=s.indices 33112

/-- Execute the second actual division and compute the critical-kernel inputs.
Its local ready state is produced by numerator_prefix in the whole endpoint. -/
theorem denominator_phase (power n psrc qsrc B : ℕ) (hPower : 0<power)
 (p q : Polynomial ℂ) (hp : p.Monic) (hDegree : p.natDegree=n)
 (hq : q.degree<((n+1:ℕ):WithBot ℕ)) (hQBefore : qsrc+2*(n+1)≤B)
 (initial : MachineState) (hpc : initial.pc=address power 5)
 (nr : NumeratorReady n psrc qsrc B p q initial)
 (hQW : ∀ i<n+1,readComplex initial.memory qsrc i=q.coeff i) :
 ∃ ticks final,execute (reductionProgram power) ticks initial=some final ∧
 final.pc=address power 7 ∧ CriticalReady n psrc qsrc B p q final ∧
 final.indices 33102=initial.indices 33102 ∧ initial.indices 33111 ≤ final.indices 33112 ∧
 final.indices 33104<2*(n+1) ∧
 (∀ x,x<B ∨ final.indices 33112≤x → final.memory x=initial.memory x) ∧
 (∀ r,33200≤r → final.indices r=initial.indices r) ∧
 (∀ r,70≤r → final.registers r=initial.registers r) ∧
 ticks≤NLABrentKungPencilReductionDivisionCall.divisionClock power (n+1)
   ((gcd p q).natDegree+1) (gcd p q).natDegree+1+(criticalAssignments power).length+1 := by
 let h:=gcd p q
 have hd : h.natDegree≤n := by rw [←hDegree];exact natDegree_le_of_dvd (gcd_dvd_left p q) hp.ne_zero
 have hHSupport : h.degree<((h.natDegree+1:ℕ):WithBot ℕ) := by
   rw [degree_eq_natDegree nr.hmonic.ne_zero];exact_mod_cast Nat.lt_succ_self h.natDegree
 have hk : 2≤2^power := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
 obtain ⟨td,d,heD,hpcD,hPcap,hWb,hPositive,hUpper,hSupport,hVW,hMemD,hID,hRD,hClockD⟩:=
   NLABrentKungPencilReductionDivisionCall.division_trace power 5 6 (n+1) (h.natDegree+1)
     qsrc (initial.indices 33101) (initial.indices 33111) (Or.inr ⟨rfl,rfl⟩) hk q h nr.hmonic hq hHSupport
     (by omega) (hQBefore.trans nr.frontlower) nr.hspan initial hpc nr.nextN nr.nextUq nr.nextP nr.nextQ nr.nextArena hQW nr.hwords
 let P:=NLAPolynomialRemainderNodeCalls.workCapacity (n+1) h.natDegree
 let wb:=initial.indices 33111+2*(h.natDegree+1)+2*(h.natDegree+1)+2*(n+1)
 let F:=wb+(10+67*(2^power))*P
 have hWbD : d.indices 1026=wb := hWb
 have hCapD : d.indices 1024=P := hPcap
 have hFEq : wb+10*P+NLAToomRootExecution.scratchWords (2^power) P=F := by
   dsimp [F,NLAToomRootExecution.scratchWords];ring
 have hFrontGrow : initial.indices 33111≤F := by dsimp [F,wb];omega
 have hPBound : P<2*(n+1) := by
   have hm : max 1 (max (h.natDegree+1) (n+1-h.natDegree))≤n+1 := by omega
   exact hUpper.trans_le (Nat.mul_le_mul_left 2 hm)
 let final:=prepared power 6 7 (criticalAssignments power) d
 have hArgsRun:=setup_execution power 6 7 (criticalAssignments power) (by decide) rfl d hpcD
 have hArgsMem : final.memory=d.memory:=prepared_memory _ _ _ _ _
 obtain ⟨hVC,hVB,hFF,hNF,hNV,hF,hV,hB⟩:=criticalAssignments_values power d
 have hVCFinal : final.indices 33104=P := hVC.trans hCapD
 have hVBFinal : final.indices 33105=wb+2*P := by simpa only [hWbD,hCapD] using hVB
 have hFFFinal : final.indices 33112=F := by simpa only [hWbD,hCapD] using hFF
 have hCache : ∀ r,33000≤r → r≤33120 → r≠33104 → r≠33105 → r≠33112 → final.indices r=initial.indices r := by
   intro r lo hi h4 h5 h12
   exact (prepared_index _ _ _ _ _ _ (by simp [criticalAssignments,destination];omega)).trans (hID r (by omega))
 have hHC : final.indices 33100=initial.indices 33100:=hCache _ (by decide) (by decide) (by decide) (by decide) (by decide)
 have hHB : final.indices 33101=initial.indices 33101:=hCache _ (by decide) (by decide) (by decide) (by decide) (by decide)
 have hHD : final.indices 33109=initial.indices 33109:=hCache _ (by decide) (by decide) (by decide) (by decide) (by decide)
 have hFC : final.indices 33102=initial.indices 33102:=hCache _ (by decide) (by decide) (by decide) (by decide) (by decide)
 have hFB : final.indices 33103=initial.indices 33103:=hCache _ (by decide) (by decide) (by decide) (by decide) (by decide)
 have hKeep (base count : ℕ) (hSpan : base+2*count ≤ initial.indices 33111) (i : ℕ) (hi : i<count) :
     readComplex final.memory base i=readComplex initial.memory base i := by
   rw [hArgsMem];exact NLAPolynomialPadCopy.readComplex_congr base i
     (hMemD _ (Or.inl (by omega))) (hMemD _ (Or.inl (by omega)))
 have hReady : CriticalReady n psrc qsrc B p q final := by
   refine ⟨inputs_of_frame _ _ _ _ _ _ nr.inputs (fun r lo hi=>hCache r lo (by omega) (by omega) (by omega) (by omega)),
     (hCache _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans nr.count,
     hHC.trans nr.hcount,hHD.trans nr.hdegree,nr.hmonic,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   · intro i hi;rw [hHB,hKeep _ _ nr.hspan i hi];exact nr.hwords i hi
   · rw [hHB,hFFFinal];exact nr.hspan.trans hFrontGrow
   · rw [hFC];exact nr.fpositive
   · rw [hFC];exact nr.fsupport
   · intro i hi;rw [hFB,hKeep _ _ nr.fspan i (by rwa [hFC] at hi)];exact nr.fwords i (by rwa [hFC] at hi)
   · rw [hFB,hFC,hFFFinal];exact nr.fspan.trans hFrontGrow
   · rw [hVCFinal];exact hPositive
   · rw [hVCFinal];exact hSupport
   · intro i hi;simpa only [hArgsMem,hVBFinal] using hVW i (by rwa [hVCFinal] at hi)
   · rw [hVBFinal,hVCFinal,hFFFinal];dsimp [F];omega
   · rw [hFFFinal];exact nr.frontlower.trans hFrontGrow
   · exact hNF.trans ((hID _ (by decide)).trans hFC.symm)
   · exact hNV.trans hVC.symm
   · exact hF.trans ((hID _ (by decide)).trans hFB.symm)
   · exact hV.trans hVB.symm
   · exact hB.trans hFF.symm
 refine ⟨td+((criticalAssignments power).length+1),final,?_,rfl,hReady,hFC,?_,?_,?_,?_,?_,?_⟩
 · rw [execute_add,heD,Option.bind_some,hArgsRun]
 · rw [hFFFinal];exact hFrontGrow
 · rw [hVCFinal];exact hPBound
 · intro x hx
   rw [hArgsMem]
   apply hMemD
   rw [show initial.indices 33111+2*(h.natDegree+1)+2*(h.natDegree+1)+2*(n+1)+10*P+
     NLAToomRootExecution.scratchWords (2^power) P=F from hFEq]
   rcases hx with hx|hx
   · exact Or.inl (hx.trans_le nr.frontlower)
   · exact Or.inr (by rwa [hFFFinal] at hx)
 · intro r hr
   exact (prepared_index _ _ _ _ _ _ (by simp [criticalAssignments,destination];omega)).trans (hID r (by omega))
 · intro r hr
   exact (congrFun (prepared_registers power 6 7 (criticalAssignments power) d) r).trans (hRD r (by omega))
 · dsimp only [h] at hClockD
   omega

end NLABrentKungPencilReductionDenominator
