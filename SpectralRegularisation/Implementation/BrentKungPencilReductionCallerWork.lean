module

public import SpectralRegularisation.Implementation.BrentKungPencilReductionExecutionWork

@[expose] public section
noncomputable section
namespace NLABrentKungPencilReductionCaller
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungPencilReductionProgram NLABrentKungPencilReductionSetup
  NLABrentKungPencilReductionCritical NLABrentKungPencilReductionExecution

theorem factorTables_pc (n psrc qsrc B pc : ℕ) (p q : Polynomial ℂ) (s : MachineState)
 (h : FactorTables n psrc qsrc B p q s) : FactorTables n psrc qsrc B p q {s with pc:=pc} := by
 exact ⟨⟨h.inputs.degreeValue,h.inputs.pSource,h.inputs.qSource,h.inputs.arena⟩,
   h.count,h.hcount,h.hdegree,h.hmonic,h.hwords,h.hspan,h.fpositive,h.fsupport,h.fwords,h.fspan,
   h.vpositive,h.vsupport,h.vwords,h.vspan,h.wpositive,h.wsupport,h.wwords,h.wspan,h.wlower,h.frontlower⟩

theorem reductionProgram_in_caller (before after : Program) (stop : Instruction)
 (power n psrc qsrc B : ℕ) (hPower : 0<power)
 (p q : Polynomial ℂ) (hp : p.Monic) (hDegree : p.natDegree=n)
 (hStrict : q.natDegree<p.natDegree)
 (initial : MachineState) (hpc : initial.pc=before.length) (hInputs : Inputs n psrc qsrc B initial)
 (hPBefore : psrc+2*(n+1)≤B) (hQBefore : qsrc+2*(n+1)≤B)
 (hPW : ∀ i<n+1,readComplex initial.memory psrc i=p.coeff i)
 (hQW : ∀ i<n+1,readComplex initial.memory qsrc i=q.coeff i) :
 ∃ ticks final,execute (embedProgram before (reductionProgram power) after stop) ticks initial=some final ∧
 (embedProgram before (reductionProgram power) after stop)[final.pc]?=some stop ∧
 final.pc=before.length+address power 9 ∧ FactorTables n psrc qsrc B p q final ∧
 final.indices 33102<2*(n+1) ∧ final.indices 33104<2*(n+1) ∧
 (∀ x,x<B ∨ final.indices 33108≤x → final.memory x=initial.memory x) ∧
 (∀ r,33200≤r → final.indices r=initial.indices r) ∧
 (∀ r,70≤r → final.registers r=initial.registers r) ∧
 (ticks:ℝ)≤prefixClock power n (gcd p q).natDegree+
   (NLABrentKungCriticalProgram.criticalClock (2^power) (final.indices 33102) (final.indices 33104):ℕ) := by
 obtain ⟨ticks,result,he,hh,hpR,tables,hNF,hNV,hm,hi,hr,ht⟩:=
   reductionProgram_correct power n psrc qsrc B hPower p q hp hDegree hStrict {initial with pc:=0} rfl
     ⟨hInputs.degreeValue,hInputs.pSource,hInputs.qSource,hInputs.arena⟩ hPBefore hQBefore hPW hQW
 have hStart : relocateState before.length {initial with pc:=0}=initial := by
   change {initial with pc:=before.length+0}=initial
   rw [Nat.add_zero,←hpc]
 have hTrace:=embedProgram_execute before (reductionProgram power) after stop ticks {initial with pc:=0} result he
 rw [hStart] at hTrace
 exact ⟨ticks,relocateState before.length result,hTrace,
   embedProgram_halt_target before (reductionProgram power) after stop result hh,
   by change before.length+result.pc=before.length+address power 9;rw [hpR],
   factorTables_pc n psrc qsrc B (before.length+result.pc) p q result tables,hNF,hNV,hm,hi,hr,ht⟩

end NLABrentKungPencilReductionCaller
