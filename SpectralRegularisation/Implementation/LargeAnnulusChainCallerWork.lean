module

public import SpectralRegularisation.Implementation.LargeAnnulusChainExecutionWork

@[expose] public section

/-! Arbitrary fetched-stop caller for the complete ordinary-input chain.
Relocation changes program counters only. The charged chain clock, physical
disk history, query success data, coefficient words and frames are retained. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusChainCaller
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree

theorem outcome_relocate {radix m B source arena k : ℕ} {p : ℂ[X]} {c : ℂ}
    (offset : ℕ) (result : MachineState)
    (h : NLALargeAnnulusChainLoop.Outcome radix m B source arena p k c result) :
    NLALargeAnnulusChainLoop.Outcome radix m B source arena p k c (relocateState offset result) := by
  rcases h with ⟨lastInput,hSuccess⟩|⟨hTag,hCount,hHistory⟩
  · refine Or.inl ⟨lastInput,?_⟩
    have hSelf : {lastInput with pc:=lastInput.pc}=lastInput := by cases lastInput;rfl
    have hInput : NLALargeAnnulusIteration.Success radix m B source arena p
        {lastInput with pc:=lastInput.pc} result := by
      rw [hSelf]
      exact hSuccess
    exact NLALargeAnnulusChainCalls.success_pc_transfer lastInput.pc
      (offset+result.pc) lastInput result hInput
  · exact Or.inr ⟨hTag,hCount,hHistory⟩

theorem chainProgram_in_caller (before after : Program) (stop : Instruction)
    (radix m B source arena : ℕ) (hRadix : 2≤radix) (hm : 200<m)
    (p : ℂ[X]) (c : ℂ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z : ℂ,p.IsRoot z → ‖z‖≤1) (hC : ‖c‖≤3)
    (hSeparate : source+2*(m+1)≤arena) (initial : MachineState)
    (hpc : initial.pc=before.length) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hB : initial.indices 197=B) (hCentre : (⟨initial.registers 0,initial.registers 1⟩ : ℂ)=c)
    (hWords : ∀ i < m+1,readComplex initial.memory source i=p.coeff i) :
    ∃ ticks final,execute (embedProgram before (NLALargeAnnulusChainProgram.chainProgram radix)
        after stop) ticks initial=some final ∧
      (embedProgram before (NLALargeAnnulusChainProgram.chainProgram radix) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+NLALargeAnnulusChainProgram.address radix 4 ∧
      ticks≤NLALargeAnnulusChainExecution.chainClock radix m B ∧
      NLALargeAnnulusChainExecution.Frame radix m B source arena p initial final ∧
      NLALargeAnnulusChainCalls.Metadata m B source arena final ∧
      NLALargeAnnulusChainLoop.Outcome radix m B source arena p
        (2+Nat.clog 2 (100*(m+3))) c final := by
  obtain ⟨ticks,result,hRun,hClock,hHalt,hEnd,hFrame,hMeta,hOut⟩:=
    NLALargeAnnulusChainExecution.chainProgram_correct radix m B source arena hRadix hm
      p c hMonic hDegree hUnit hC hSeparate {initial with pc:=0} rfl
      hM hSource hArena hB hCentre hWords
  have hStart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hCall:=embedProgram_execute before (NLALargeAnnulusChainProgram.chainProgram radix)
    after stop ticks {initial with pc:=0} result hRun
  rw [hStart] at hCall
  exact ⟨ticks,relocateState before.length result,hCall,
    embedProgram_halt_target before _ after stop result hHalt,
    congrArg (before.length+·) hEnd,hClock,hFrame,hMeta,outcome_relocate before.length result hOut⟩

end NLALargeAnnulusChainCaller
end
