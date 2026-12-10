module

public import SpectralRegularisation.Implementation.QuotientProductBaseRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductBaseCaller
open DeterministicSpectralRegularisation
open NLAQuotientProductBaseProgram NLAQuotientProductBaseData NLAQuotientProductBaseRoot

theorem baseProgram_in_caller (before after : Program) (stop : Instruction)
    (N a b output temp : ℕ) (initial : MachineState) (hp : initial.pc=before.length)
    (hN : 0<N) (hCount : initial.indices 71000=N) (ha : initial.indices 71001=a)
    (hb : initial.indices 71002=b) (ho : initial.indices 71003=output) (htemp : initial.indices 71004=temp)
    (hA : a+2*N ≤ output) (hB : b+2*N ≤ output) (hTemp : output+4*N ≤ temp) :
    ∃ticks final,execute (embedProgram before baseProgram after stop) ticks initial=some final ∧
      (embedProgram before baseProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address 7 ∧ Result N a b output temp initial final ∧ ticks ≤ baseClock N := by
  obtain ⟨ticks,z,he,hh,hpc,hr,hc⟩:=baseProgram_correct N a b output temp {initial with pc:=0}
    rfl hN hCount ha hb ho htemp hA hB hTemp
  have hStart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hp]
  refine ⟨ticks,relocateState before.length z,?_,embedProgram_halt_target before baseProgram after stop z hh,
    by change before.length+z.pc=_;rw [hpc],?_,hc⟩
  · have h:=embedProgram_execute before baseProgram after stop ticks {initial with pc:=0} z he
    rw [hStart] at h
    exact h
  · exact ⟨hr.metadata,hr.values,hr.memoryFrame,hr.indexFrame,hr.realFrame⟩

theorem exists_uniform_caller : ∃code : Program,∃C : ℕ,∀(before after : Program)(stop : Instruction)
    (N a b output temp : ℕ)(initial : MachineState),initial.pc=before.length →
    0<N → N ≤ 32 → initial.indices 71000=N → initial.indices 71001=a → initial.indices 71002=b →
    initial.indices 71003=output → initial.indices 71004=temp →
    a+2*N ≤ output → b+2*N ≤ output → output+4*N ≤ temp →
    ∃ticks final,execute (embedProgram before code after stop) ticks initial=some final ∧
      (embedProgram before code after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address 7 ∧ Result N a b output temp initial final ∧ ticks ≤ C*N := by
  refine ⟨baseProgram,baseConstant,?_⟩
  intro before after stop N a b output temp initial hp hN hSmall hCount ha hb ho htemp hA hB hTemp
  obtain ⟨ticks,final,he,hf,hpc,hr,ht⟩:=baseProgram_in_caller before after stop N a b output temp initial hp
    hN hCount ha hb ho htemp hA hB hTemp
  exact ⟨ticks,final,he,hf,hpc,hr,ht.trans (baseClock_le_linear N hN hSmall)⟩

end NLAQuotientProductBaseCaller
