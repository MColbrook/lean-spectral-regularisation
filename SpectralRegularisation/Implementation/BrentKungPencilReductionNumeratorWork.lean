module

public import SpectralRegularisation.Implementation.BrentKungPencilReductionGcdPrefixWork

@[expose] public section
noncomputable section
namespace NLABrentKungPencilReductionNumerator
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
  NLABrentKungPencilReductionProgram NLABrentKungPencilReductionSetup
  NLABrentKungPencilReductionGcdPrefix

/-- Established by the executed original-input prefix, not supplied at its entry. -/
structure NumeratorReady (n psrc qsrc B : ℕ) (p q : Polynomial ℂ) (s : MachineState) : Prop where
 inputs : Inputs n psrc qsrc B s
 count : s.indices 33120=n+1
 hcount : s.indices 33100=(gcd p q).natDegree+1
 hdegree : s.indices 33109=(gcd p q).natDegree
 hmonic : (gcd p q).Monic
 hwords : ∀ i<(gcd p q).natDegree+1,readComplex s.memory (s.indices 33101) i=(gcd p q).coeff i
 hspan : s.indices 33101+2*((gcd p q).natDegree+1)≤s.indices 33111
 fpositive : 0<s.indices 33102
 fsupport : (p/gcd p q).degree<(s.indices 33102:WithBot ℕ)
 fwords : ∀ i<s.indices 33102,readComplex s.memory (s.indices 33103) i=(p/gcd p q).coeff i
 fspan : s.indices 33103+2*s.indices 33102≤s.indices 33111
 flower : B≤s.indices 33103
 frontlower : B≤s.indices 33111
 nextN : s.indices 1041=n+1
 nextUq : s.indices 1045=(gcd p q).natDegree+1
 nextP : s.indices 1040=qsrc
 nextQ : s.indices 1044=s.indices 33101
 nextArena : s.indices 1047=s.indices 33111

theorem numerator_prefix (power n psrc qsrc B : ℕ) (hPower : 0<power)
 (p q : Polynomial ℂ) (hp : p.Monic) (hDegree : p.natDegree=n)
 (hq : q.degree<((n+1:ℕ):WithBot ℕ)) (hOrder : q.natDegree≤p.natDegree)
 (initial : MachineState) (hpc : initial.pc=0) (hInputs : Inputs n psrc qsrc B initial)
 (hPBefore : psrc+2*(n+1)≤B) (hQBefore : qsrc+2*(n+1)≤B)
 (hPW : ∀ i<n+1,readComplex initial.memory psrc i=p.coeff i)
 (hQW : ∀ i<n+1,readComplex initial.memory qsrc i=q.coeff i) :
 ∃ ticks final,execute (reductionProgram power) ticks initial=some final ∧
 final.pc=address power 5 ∧ NumeratorReady n psrc qsrc B p q final ∧
 final.indices 33102<2*(n+1) ∧
 (∀ x,x<B ∨ final.indices 33111≤x → final.memory x=initial.memory x) ∧
 (∀ r,33200≤r → final.indices r=initial.indices r) ∧
 (∀ r,70≤r → final.registers r=initial.registers r) ∧
 (ticks:ℝ)≤(gcdAssignments.length+1:ℕ)+NLABrentKungPencilReductionGcdCall.gcdClock power n+1+
   (numeratorAssignments.length+1:ℕ)+
   (NLABrentKungPencilReductionDivisionCall.divisionClock power (n+1) ((gcd p q).natDegree+1) (gcd p q).natDegree:ℕ)+1+
   ((denominatorAssignments power).length+1:ℕ) := by
 let h:=gcd p q
 have hd : h.natDegree≤n := by
   rw [←hDegree];exact natDegree_le_of_dvd (gcd_dvd_left p q) hp.ne_zero
 have hpSupport : p.degree<((n+1:ℕ):WithBot ℕ) := by
   rw [degree_eq_natDegree hp.ne_zero,hDegree];exact_mod_cast Nat.lt_succ_self n
 obtain ⟨tg,g,he,hpcG,hInG,hCntG,hHCntG,hHDegG,hMonic,hHW,hSpan,hLower,hN,hUq,hP,hQ,hB,hMemG,hIG,hRG,hClockG⟩:=
   gcd_prefix power n psrc qsrc B hPower p q hp hDegree hq hOrder initial hpc hInputs hPBefore hQBefore hPW hQW
 have hLow : B≤g.indices 33110 := by omega
 have hPWords : ∀ i<n+1,readComplex g.memory psrc i=p.coeff i := by
   intro i hi
   rw [NLAPolynomialPadCopy.readComplex_congr psrc i
     (hMemG _ (Or.inl (by omega))) (hMemG _ (Or.inl (by omega)))]
   exact hPW i hi
 have hHSupport : h.degree<((h.natDegree+1:ℕ):WithBot ℕ) := by
   rw [degree_eq_natDegree hMonic.ne_zero];exact_mod_cast Nat.lt_succ_self h.natDegree
 have hk : 2≤2^power := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
 obtain ⟨td,d,heD,hpcD,hPcap,hWb,hPositive,hUpper,hSupport,hFW,hMemD,hID,hRD,hClockD⟩:=
   NLABrentKungPencilReductionDivisionCall.division_trace power 3 4 (n+1) (h.natDegree+1)
     psrc (g.indices 33101) (g.indices 33110) (Or.inl ⟨rfl,rfl⟩) hk p h hMonic hpSupport hHSupport
     (by omega) (hPBefore.trans hLow) hSpan g hpcG hN hUq hP hQ hB hPWords hHW
 let P:=NLAPolynomialRemainderNodeCalls.workCapacity (n+1) h.natDegree
 let wb:=g.indices 33110+2*(h.natDegree+1)+2*(h.natDegree+1)+2*(n+1)
 let F:=wb+(10+67*(2^power))*P
 have hWbD : d.indices 1026=wb := hWb
 have hCapD : d.indices 1024=P := hPcap
 have hFEq : wb+10*P+NLAToomRootExecution.scratchWords (2^power) P=F := by
   dsimp [F,NLAToomRootExecution.scratchWords];ring
 have hFrontGrow : g.indices 33110≤F := by dsimp [F,wb];omega
 have hPBound : P<2*(n+1) := by
   have hMax : max 1 (max (h.natDegree+1) (n+1-h.natDegree))≤n+1 := by omega
   exact hUpper.trans_le (Nat.mul_le_mul_left 2 hMax)
 let final:=prepared power 4 5 (denominatorAssignments power) d
 have hArgsRun:=setup_execution power 4 5 (denominatorAssignments power) (by decide) rfl d hpcD
 have hArgsMem : final.memory=d.memory:=prepared_memory _ _ _ _ _
 obtain ⟨hFC,hFB,hFF,hNextN,hNextU,hNextP,hNextQ,hNextB⟩:=denominatorAssignments_values power d
 have hFCFinal : final.indices 33102=P := hFC.trans hCapD
 have hFBFinal : final.indices 33103=wb+2*P := by simpa only [hWbD,hCapD] using hFB
 have hFFFinal : final.indices 33111=F := by simpa only [hWbD,hCapD] using hFF
 have hCache : ∀ r,33000≤r → r≤33120 → r≠33102 → r≠33103 → r≠33111 → final.indices r=g.indices r := by
   intro r lo hi h2 h3 h11
   exact (prepared_index _ _ _ _ _ _ (by simp [denominatorAssignments,destination];omega)).trans (hID r (by omega))
 have h33101 : final.indices 33101=g.indices 33101:=hCache _ (by decide) (by decide) (by decide) (by decide) (by decide)
 have hReady : NumeratorReady n psrc qsrc B p q final := by
   refine ⟨inputs_of_frame _ _ _ _ _ _ hInG (fun r lo hi=>hCache r lo (by omega) (by omega) (by omega) (by omega)),
     (hCache _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hCntG,
     (hCache _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hHCntG,
     (hCache _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hHDegG,hMonic,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   · intro i hi
     rw [hArgsMem,h33101,NLAPolynomialPadCopy.readComplex_congr (g.indices 33101) i
       (hMemD _ (Or.inl (by omega))) (hMemD _ (Or.inl (by omega)))]
     exact hHW i hi
   · rw [h33101,hFFFinal];exact hSpan.trans hFrontGrow
   · rw [hFCFinal];exact hPositive
   · rw [hFCFinal];exact hSupport
   · intro i hi;simpa only [hArgsMem,hFBFinal,hFCFinal] using hFW i (by simpa only [hFCFinal] using hi)
   · rw [hFBFinal,hFCFinal,hFFFinal];dsimp [F];omega
   · rw [hFBFinal];dsimp [wb];omega
   · rw [hFFFinal];exact hLow.trans hFrontGrow
   · exact hNextN.trans ((hID _ (by decide)).trans hCntG)
   · exact hNextU.trans ((hID _ (by decide)).trans hHCntG)
   · exact hNextP.trans ((hID _ (by decide)).trans hInG.qSource)
   · exact hNextQ.trans ((hID _ (by decide)).trans h33101.symm)
   · exact hNextB.trans hFF.symm
 refine ⟨tg+td+((denominatorAssignments power).length+1),final,?_,rfl,hReady,?_,?_,?_,?_,?_⟩
 · rw [execute_add,execute_add,he,Option.bind_some,heD,Option.bind_some,hArgsRun]
 · rw [hFCFinal];exact hPBound
 · intro x hx
   have hxD : x<g.indices 33110 ∨ wb+10*P+NLAToomRootExecution.scratchWords (2^power) P≤x := by
     rw [hFEq];rcases hx with hx|hx;exact Or.inl (hx.trans_le hLow);exact Or.inr (by rwa [hFFFinal] at hx)
   have hxG : x<B ∨ g.indices 33110≤x := by
     rcases hx with hx|hx;exact Or.inl hx;exact Or.inr (hFrontGrow.trans (by rwa [hFFFinal] at hx))
   rw [hArgsMem,hMemD x hxD,hMemG x hxG]
 · intro r hr
   exact (prepared_index _ _ _ _ _ _ (by simp [denominatorAssignments,destination];omega)).trans
     ((hID r (by omega)).trans (hIG r hr))
 · intro r hr
   exact (congrFun (prepared_registers power 4 5 (denominatorAssignments power) d) r).trans
     ((hRD r (by omega)).trans (hRG r hr))
 · have hD : (td:ℝ)≤(NLABrentKungPencilReductionDivisionCall.divisionClock power (n+1) (h.natDegree+1) h.natDegree:ℕ)+1 := by exact_mod_cast hClockD
   dsimp only [h] at hD
   push_cast at hClockG hD ⊢;linarith

end NLABrentKungPencilReductionNumerator
