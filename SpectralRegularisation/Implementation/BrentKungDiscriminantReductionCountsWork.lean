module

public import SpectralRegularisation.Implementation.BrentKungPencilReductionExecutionWork

@[expose] public section
/- Count-strengthening replay of this author's frozen Pencil35 phase proofs.
The unchanged proof parts and old public theorems receive zero new credit.
Frozen Pencil35 sources/objects remain unchanged; these two new conclusions
expose the actual W-count needed by the complete discriminant runtime. -/
noncomputable section
namespace NLABrentKungDiscriminantReductionCounts
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
  NLABrentKungPencilReductionProgram NLABrentKungPencilReductionSetup
  NLABrentKungPencilReductionNumerator NLABrentKungPencilReductionDenominator
  NLABrentKungPencilReductionCritical NLABrentKungPencilReductionExecution

/-- The actual final phase computes both derivatives, the two products and W.
Zero denominators remain valid here; a later degree branch detects that case. -/
theorem critical_phase_with_count (power n psrc qsrc B : ℕ) (hPower : 0<power)
 (p q : Polynomial ℂ) (initial : MachineState) (hpc : initial.pc=address power 7)
 (cr : CriticalReady n psrc qsrc B p q initial) :
 ∃ ticks final,execute (reductionProgram power) ticks initial=some final ∧ Halted (reductionProgram power) final ∧
 final.pc=address power 9 ∧ FactorTables n psrc qsrc B p q final ∧
 final.indices 33106=2*NLABrentKungCriticalProgram.capacity (final.indices 33102) (final.indices 33104)-1 ∧
 final.indices 33102=initial.indices 33102 ∧ final.indices 33104=initial.indices 33104 ∧
 initial.indices 33112 ≤ final.indices 33108 ∧
 (∀ x,x<B ∨ final.indices 33108≤x → final.memory x=initial.memory x) ∧
 (∀ r,33200≤r → final.indices r=initial.indices r) ∧
 (∀ r,70≤r → final.registers r=initial.registers r) ∧
 ticks≤NLABrentKungCriticalProgram.criticalClock (2^power) (initial.indices 33102) (initial.indices 33104)+
   1+returnAssignments.length+1 := by
 let NF:=initial.indices 33102
 let NV:=initial.indices 33104
 let arena:=initial.indices 33112
 let f:=p/gcd p q
 let v:=q/gcd p q
 have hk : 2≤2^power := Nat.succ_le_of_lt (Nat.one_lt_two_pow (by omega))
 obtain ⟨tc,r,heC,hhC,hpcC,hClock,hN,hPos,hOut,hEnd,hW,hWSupport,hFW,hVW,hMemC,hIC,hRC⟩:=
   NLABrentKungCriticalExecution.criticalProgram_correct (2^power) NF NV (initial.indices 33103)
     (initial.indices 33105) arena hk f v cr.fsupport cr.vsupport cr.fspan cr.vspan {initial with pc:=0} rfl
     ⟨cr.criticalNF,cr.criticalNV,cr.criticalF,cr.criticalV,cr.criticalB⟩ cr.fwords cr.vwords
 let middle:=callResult power 7 8 r
 have hCall:=execute_call power 7 8 (NLABrentKungCriticalProgram.criticalProgram (2^power))
   (by decide) rfl initial r hpc tc heC hhC
 let final:=prepared power 8 9 returnAssignments middle
 have hArgsRun:=setup_execution power 8 9 returnAssignments (by decide) rfl middle rfl
 have hArgsMem : final.memory=r.memory := prepared_memory _ _ _ _ _
 obtain ⟨hWN,hWO,hWE⟩:=returnAssignments_values power middle
 have hCount : final.indices 33106=2*NLABrentKungCriticalProgram.capacity NF NV-1 := hWN.trans hN
 have hOutput : final.indices 33107=NLABrentKungCriticalProgram.outputBase NF NV arena := hWO.trans hOut
 have hFront : final.indices 33108=NLABrentKungCriticalProgram.workspaceEnd (2^power) NF NV arena := hWE.trans hEnd
 have hCache : ∀ i,33000 ≤ i → i ≤ 33120 → i≠33106 → i≠33107 → i≠33108 → final.indices i=initial.indices i := by
   intro i lo hi h6 h7 h8
   exact (prepared_index _ _ _ _ _ _ (by simp [returnAssignments,destination];omega)).trans (hIC i (by omega))
 have hHC : final.indices 33100=initial.indices 33100:=hCache _ (by decide) (by decide) (by decide) (by decide) (by decide)
 have hHB : final.indices 33101=initial.indices 33101:=hCache _ (by decide) (by decide) (by decide) (by decide) (by decide)
 have hHD : final.indices 33109=initial.indices 33109:=hCache _ (by decide) (by decide) (by decide) (by decide) (by decide)
 have hFC : final.indices 33102=initial.indices 33102:=hCache _ (by decide) (by decide) (by decide) (by decide) (by decide)
 have hFB : final.indices 33103=initial.indices 33103:=hCache _ (by decide) (by decide) (by decide) (by decide) (by decide)
 have hVC : final.indices 33104=initial.indices 33104:=hCache _ (by decide) (by decide) (by decide) (by decide) (by decide)
 have hVB : final.indices 33105=initial.indices 33105:=hCache _ (by decide) (by decide) (by decide) (by decide) (by decide)
 have hArenaGrow : arena≤NLABrentKungCriticalProgram.workspaceEnd (2^power) NF NV arena := by
   dsimp [NLABrentKungCriticalProgram.workspaceEnd,NLABrentKungCriticalProgram.outputBase];omega
 have hKeep (base count : ℕ) (hs : base+2*count ≤ arena) (i : ℕ) (hi : i<count) :
   readComplex final.memory base i=readComplex initial.memory base i := by
   rw [hArgsMem];exact NLAPolynomialPadCopy.readComplex_congr base i
     (hMemC _ (Or.inl (by omega))) (hMemC _ (Or.inl (by omega)))
 have hResult : FactorTables n psrc qsrc B p q final := by
   refine ⟨inputs_of_frame _ _ _ _ _ _ cr.inputs (fun i lo hi=>hCache i lo (by omega) (by omega) (by omega) (by omega)),
     (hCache _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans cr.count,
     hHC.trans cr.hcount,hHD.trans cr.hdegree,cr.hmonic,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   · intro i hi;rw [hHB,hKeep _ _ cr.hspan i hi];exact cr.hwords i hi
   · rw [hHB,hFront];exact cr.hspan.trans hArenaGrow
   · rw [hFC];exact cr.fpositive
   · rw [hFC];exact cr.fsupport
   · intro i hi;rw [hFB,hKeep _ _ cr.fspan i (by rwa [hFC] at hi)];exact cr.fwords i (by rwa [hFC] at hi)
   · rw [hFB,hFC,hFront];exact cr.fspan.trans hArenaGrow
   · rw [hVC];exact cr.vpositive
   · rw [hVC];exact cr.vsupport
   · intro i hi;rw [hVB,hKeep _ _ cr.vspan i (by rwa [hVC] at hi)];exact cr.vwords i (by rwa [hVC] at hi)
   · rw [hVB,hVC,hFront];exact cr.vspan.trans hArenaGrow
   · exact hWN.symm ▸ hPos
   · rw [hCount];exact hWSupport
   · intro i hi;simpa only [hArgsMem,hOutput] using hW i (by rwa [hCount] at hi)
   · rw [hOutput,hCount,hFront]
     have hm:=Nat.mul_le_mul_right (NLABrentKungCriticalProgram.capacity NF NV)
       (show 4≤2*(4+67*(2^power)) by omega)
     dsimp [NLABrentKungCriticalProgram.workspaceEnd];omega
   · rw [hOutput];dsimp [NLABrentKungCriticalProgram.outputBase];exact cr.frontlower.trans (by omega)
   · rw [hFront];exact cr.frontlower.trans hArenaGrow
 refine ⟨tc+1+(returnAssignments.length+1),final,?_,root_halted power final rfl,rfl,hResult,(by simpa only [hFC,hVC] using hCount),hFC,hVC,?_,?_,?_,?_,?_⟩
 · rw [execute_add,hCall,Option.bind_some,hArgsRun]
 · rw [hFront];exact hArenaGrow
 · intro x hx;rw [hArgsMem];apply hMemC
   rcases hx with hx|hx
   · exact Or.inl (hx.trans_le cr.frontlower)
   · exact Or.inr (by rwa [hFront] at hx)
 · intro i hi
   exact (prepared_index _ _ _ _ _ _ (by simp [returnAssignments,destination];omega)).trans (hIC i (by omega))
 · intro i hi
   exact (congrFun (prepared_registers power 8 9 returnAssignments middle) i).trans (hRC i (by omega))
 · dsimp only [NF,NV] at hClock
   omega


/-- One fixed program from the original p/q coefficient arrays computes all
four polynomial tables. No gcd, quotient, critical polynomial, allocation,
intermediate table, child trace or clock is supplied to this endpoint. -/
theorem reductionProgram_with_counts (power n psrc qsrc B : ℕ) (hPower : 0<power)
 (p q : Polynomial ℂ) (hp : p.Monic) (hDegree : p.natDegree=n)
 (hStrict : q.natDegree<p.natDegree)
 (initial : MachineState) (hpc : initial.pc=0) (hInputs : Inputs n psrc qsrc B initial)
 (hPBefore : psrc+2*(n+1)≤B) (hQBefore : qsrc+2*(n+1)≤B)
 (hPW : ∀ i<n+1,readComplex initial.memory psrc i=p.coeff i)
 (hQW : ∀ i<n+1,readComplex initial.memory qsrc i=q.coeff i) :
 ∃ ticks final,execute (reductionProgram power) ticks initial=some final ∧ Halted (reductionProgram power) final ∧
 final.pc=address power 9 ∧ FactorTables n psrc qsrc B p q final ∧
 final.indices 33102<2*(n+1) ∧ final.indices 33104<2*(n+1) ∧
 final.indices 33106≤8*(n+1)+1 ∧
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
 obtain ⟨tc,final,ec,hh,hpcF,tables,hWCount,hNFc,hNVc,hGrowC,mc,ci,creal,cc⟩:=
   critical_phase_with_count power n psrc qsrc B hPower p q b pcb cr
 refine ⟨tn+td+tc,final,?_,hh,hpcF,tables,?_,?_,?_,?_,?_,?_,?_⟩
 · rw [execute_add,execute_add,en,Option.bind_some,ed,Option.bind_some,ec]
 · rw [hNFc,hNFb];exact hNF
 · rw [hNVc];exact hNV
 · rw [hWCount,hNFc,hNFb,hNVc];unfold NLABrentKungCriticalProgram.capacity;omega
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


end NLABrentKungDiscriminantReductionCounts
