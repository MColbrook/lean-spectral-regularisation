module

public import SpectralRegularisation.Implementation.QuotientPolynomialFoldRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialFoldCaller
open DeterministicSpectralRegularisation
open NLAQuotientPolynomialFoldProgram NLAQuotientPolynomialFoldLoop NLAQuotientPolynomialFoldRoot

theorem foldProgram_in_caller (before after : Program) (stop : Instruction)
    (L D source output : ℕ) (initial : MachineState) (hp : initial.pc=before.length)
    (hm : initial.indices 67000=L) (hb : initial.indices 67001=D)
    (hs : initial.indices 67002=source) (ho : initial.indices 67003=output)
    (hsep : source+4*L*D ≤ output ∨ output+2*L*D ≤ source) :
    ∃ticks final,execute (embedProgram before foldProgram after stop) ticks initial=some final ∧
      (embedProgram before foldProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address 7 ∧ Result L D source output initial final ∧
      ticks ≤ foldClock L D := by
  obtain ⟨ticks,z,he,hh,hpc,hr,hc⟩:=foldProgram_correct L D source output {initial with pc:=0}
    rfl hm hb hs ho hsep
  have hstart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hp]
  refine ⟨ticks,relocateState before.length z,?_,embedProgram_halt_target before foldProgram after stop z hh,
    by change before.length+z.pc=_;rw [hpc],?_,hc⟩
  · have h:=embedProgram_execute before foldProgram after stop ticks {initial with pc:=0} z he
    rw [hstart] at h
    exact h
  · exact ⟨hr.metadata,hr.values,hr.memoryFrame,hr.indexFrame,hr.realFrame⟩

theorem exists_uniform_caller : ∃code : Program,∃C : ℕ,∀(before after : Program)(stop : Instruction)
    (L D source output : ℕ)(initial : MachineState),initial.pc=before.length →
    initial.indices 67000=L → initial.indices 67001=D → initial.indices 67002=source →
    initial.indices 67003=output → source+4*L*D ≤ output ∨ output+2*L*D ≤ source →
    ∃ticks final,execute (embedProgram before code after stop) ticks initial=some final ∧
      (embedProgram before code after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address 7 ∧ Result L D source output initial final ∧
      ticks ≤ C*(L+1)*(D+1) ∧ (0<L → 0<D → ticks ≤ C*L*D) := by
  refine ⟨foldProgram,60,?_⟩
  intro before after stop L D source output initial hp hm hb hs ho hsep
  obtain ⟨ticks,final,he,hf,hpc,hr,ht⟩:=foldProgram_in_caller before after stop L D source output initial
    hp hm hb hs ho hsep
  exact ⟨ticks,final,he,hf,hpc,hr,ht.trans (foldClock_le_all L D),
    fun hm hb=>ht.trans (foldClock_le_volume L D hm hb)⟩

end NLAQuotientPolynomialFoldCaller
