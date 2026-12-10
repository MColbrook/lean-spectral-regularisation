module

public import SpectralRegularisation.Implementation.BalancedRecoveryQuotientProgramWork

@[expose] public section

/-! Concrete Toom division, final physical factor pointers and ParentCache frame. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryQuotientExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAUniformMatrixScheduler NLABalancedRecoveryQuotientProgram

theorem quotient_monic_degree (m k : ℕ) (hk : k ≤ m) (p q : ℂ[X])
    (hp : p.Monic) (hdp : p.natDegree=m) (hq : q.Monic) (hdq : q.natDegree=k) :
    (p /ₘ q).Monic ∧ (p /ₘ q).natDegree=m-k := by
  constructor
  · change (p /ₘ q).leadingCoeff=1
    rw [leadingCoeff_divByMonic_of_monic hq,hp.leadingCoeff]
    rw [degree_eq_natDegree hq.ne_zero,degree_eq_natDegree hp.ne_zero,hdq,hdp]
    exact_mod_cast hk
  · rw [natDegree_divByMonic _ hq,hdp,hdq]

theorem quotientProgram_correct (radix m k psrc qsrc B : ℕ) (hRadix : 2 ≤ radix) (hk : k ≤ m)
    (p q : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree=m) (hq : q.Monic) (hdq : q.natDegree=k)
    (hpBefore : psrc+2*(m+1) ≤ B) (hqBefore : qsrc+2*(k+1) ≤ B)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 32000=m) (hK : s.indices 32009=k)
    (hP : s.indices 33302=psrc) (hQ : s.indices 16=qsrc) (hB : s.indices 17=B)
    (hPW : ∀ i<m+1,readComplex s.memory psrc i=p.coeff i)
    (hQW : ∀ i<k+1,readComplex s.memory qsrc i=q.coeff i) :
    ∃ ticks final,execute (quotientProgram radix) ticks s=some final ∧ Halted (quotientProgram radix) final ∧
      ticks ≤ rootClock radix m k ∧ final.indices 0=k ∧ final.indices 16=qsrc ∧
      final.indices 17=workBase m k B+2*capacity m k ∧ final.indices 18=workspaceEnd radix m k B ∧
      final.indices 32040=qsrc ∧ final.indices 32041=final.indices 17 ∧
      final.indices 32042=k+1 ∧ final.indices 32043=m-k+1 ∧
      final.indices 32044=final.indices 18 ∧ final.indices 32003=final.indices 18 ∧
      (p /ₘ q).Monic ∧ (p /ₘ q).natDegree=m-k ∧
      (∀ i<k+1,readComplex final.memory qsrc i=q.coeff i) ∧
      (∀ i<m-k+1,readComplex final.memory (final.indices 17) i=(p /ₘ q).coeff i) ∧
      (∀ x,x<B ∨ workspaceEnd radix m k B ≤ x → final.memory x=s.memory x) ∧
      (∀ i,1053 ≤ i → i∉privateIndices → final.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → final.registers i=s.registers i) := by
  let a:=run setupAssignments {s with pc:=0}
  obtain ⟨haN,haU,haP,haQ,haB,ha40,haz,hao,hat,haMem,haReal⟩:=setup_values m k psrc qsrc B s hM hK hP hQ hB
  obtain ⟨haRun,haHalt,_⟩:=program_correct setupAssignments {s with pc:=0} rfl
  have hpDegree : p.degree<((m+1:ℕ):WithBot ℕ) := by rw [degree_eq_natDegree hp.ne_zero,hdp];exact_mod_cast Nat.lt_succ_self m
  have hqDegree : q.degree<((k+1:ℕ):WithBot ℕ) := by rw [degree_eq_natDegree hq.ne_zero,hdq];exact_mod_cast Nat.lt_succ_self k
  obtain ⟨td,v,hDRun,hDHalt,hDPC,hCap,hWork,hDdegree,hLen,hMP,hLP,hPos,hBound,hQuot,hRem,hDMem,hDIdx,hDReal,hDClock⟩:=
    NLAFastMonicDivisionMachine.divisionProgram_correct (NLAToomRootProgram.rootProgram radix)
      (NLAToomRootExecution.scratchWords radix) (NLAToomRootExecution.rootClock radix)
      (NLAToomProductBackend.productBackend radix hRadix) (m+1) (k+1) psrc qsrc B
      hpBefore hqBefore p q hq hpDegree hqDegree {a with pc:=0} rfl haN haU haP haQ haB
      (by intro i hi;change readComplex a.memory psrc i=p.coeff i;rw [haMem];exact hPW i hi)
      (by intro i hi;change readComplex a.memory qsrc i=q.coeff i;rw [haMem];exact hQW i hi)
  have hCap' : v.indices 1024=capacity m k := by simpa only [hdq,capacity] using hCap
  have hWork' : v.indices 1026=workBase m k B := by simpa only [hdq,workBase] using hWork
  have hLen' : v.indices 1046=m-k+1 := by simpa only [hdq,show m+1-k=m-k+1 by omega] using hLen
  have hv40 : v.indices 32040=qsrc := (hDIdx 32040 (by decide)).trans ha40
  have hvK : v.indices 32009=k := (hDIdx 32009 (by decide)).trans
    ((assignment_frame radix setupAssignments (Or.inl rfl) _ 32009 (by decide) (by decide)).trans hK)
  have hvz : v.indices 32013=0 := (hDIdx 32013 (by decide)).trans haz
  have hvo : v.indices 32014=1 := (hDIdx 32014 (by decide)).trans hao
  have hvt : v.indices 32015=2 := (hDIdx 32015 (by decide)).trans hat
  let z:=run (finishAssignments radix) {v with pc:=0}
  obtain ⟨hz0,hz16,hz17,hz18,hz40,hz41,hz42,hz43,hz44,hz03,hzMem,hzReal⟩:=
    finish_values radix m k qsrc B (capacity m k) (m-k+1) v hCap' hWork' hLen' hv40 hvK hvz hvo hvt
  obtain ⟨hzRun,hzHalt,_⟩:=program_correct (finishAssignments radix) {v with pc:=0} rfl
  have hTrace : ChainExecution (sources radix) s (10+1+(td+1+(12+1+0))) z := by
    exact ChainExecution.cons _ _ _ _ _ _ _ (by simpa [setupAssignments] using haRun) haHalt
      (ChainExecution.cons _ _ _ _ _ _ _ hDRun hDHalt
      (ChainExecution.cons _ _ _ _ _ _ _ (by simpa [finishAssignments] using hzRun) hzHalt (ChainExecution.nil z)))
  let final:MachineState:={z with pc:=size radix}
  have hRun:=quotient_trace_executes radix s z _ hTrace
  have hs0 : {s with pc:=0}=s := by rw [←hpc]
  rw [hs0] at hRun
  have hFrame : ∀ x,x<B ∨ workspaceEnd radix m k B ≤ x → z.memory x=s.memory x := by
    intro x hx
    rw [hzMem]
    have hh : x<B ∨ (B+2*(q.natDegree+1)+2*(m+1))+10*(NLATruncatedReciprocalMachine.workCapacity (q.natDegree+1) ((m+1)-q.natDegree))+
        NLAToomRootExecution.scratchWords radix (NLATruncatedReciprocalMachine.workCapacity (q.natDegree+1) ((m+1)-q.natDegree)) ≤ x := by
      simpa only [hdq,workspaceEnd,workBase,capacity,NLAToomRootExecution.scratchWords,Nat.mul_add,Nat.add_mul,Nat.add_assoc] using hx
    rw [hDMem x hh,haMem]
  refine ⟨_,final,hRun,quotient_halted radix final rfl,?_,hz0,hz16,hz17,hz18,hz40,?_,hz42,hz43,?_,?_,
    (quotient_monic_degree m k hk p q hp hdp hq hdq).1,(quotient_monic_degree m k hk p q hp hdp hq hdq).2,?_,?_,hFrame,?_,?_⟩
  · dsimp [rootClock,capacity]
    simp only [hdq] at hDClock
    omega
  · change z.indices 32041=z.indices 17;rw [hz41,hz17]
  · change z.indices 32044=z.indices 18;rw [hz44,hz18]
  · change z.indices 32003=z.indices 18;rw [hz03,hz18]
  · intro i hi
    unfold readComplex
    rw [hFrame (qsrc+2*i) (by omega),hFrame (qsrc+2*i+1) (by omega)]
    exact hQW i hi
  · intro i hi;change readComplex z.memory (z.indices 17) i=_
    rw [hzMem,hz17]
    have hQuot' : ∀ j<capacity m k,readComplex v.memory (workBase m k B+2*capacity m k) j=(p /ₘ q).coeff j := by
      simpa only [hdq,capacity,workBase] using hQuot
    apply hQuot' i
    have hLP' : m-k+1 ≤ capacity m k := by simpa only [hdq,capacity,show m+1-k=m-k+1 by omega] using hLP
    omega
  · intro i hi hn;change z.indices i=s.indices i
    rw [assignment_frame radix (finishAssignments radix) (Or.inr rfl) _ i hi hn,hDIdx i hi,
      assignment_frame radix setupAssignments (Or.inl rfl) _ i hi hn]
  · intro i hi;change z.registers i=s.registers i
    rw [hzReal,hDReal i hi,haReal]

end NLABalancedRecoveryQuotientExecution
end
