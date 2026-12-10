module

public import SpectralRegularisation.Implementation.QuotientPolynomialPackingRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialPackingCaller
open DeterministicSpectralRegularisation
open NLAQuotientPolynomialPackingProgram NLAQuotientPolynomialPackingLoop NLAQuotientPolynomialPackingRoot

theorem packingProgram_in_caller (before after : Program) (stop : Instruction)
    (m b source output : ℕ) (initial : MachineState) (hp : initial.pc=before.length)
    (hm : initial.indices 66000=m) (hb : initial.indices 66001=b)
    (hs : initial.indices 66002=source) (ho : initial.indices 66003=output)
    (hsep : source+2*m*b ≤ output) :
    ∃ticks final,execute (embedProgram before packingProgram after stop) ticks initial=some final ∧
      (embedProgram before packingProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address 8 ∧ Result m b source output initial final ∧
      ticks ≤ packingClock m b := by
  obtain ⟨ticks,z,he,hh,hpc,hr,hc⟩:=packingProgram_correct m b source output {initial with pc:=0}
    rfl hm hb hs ho hsep
  have hstart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hp]
  refine ⟨ticks,relocateState before.length z,?_,embedProgram_halt_target before packingProgram after stop z hh,
    by change before.length+z.pc=_;rw [hpc],?_,hc⟩
  · have h:=embedProgram_execute before packingProgram after stop ticks {initial with pc:=0} z he
    rw [hstart] at h
    exact h
  · exact ⟨hr.metadata,hr.values,hr.memoryFrame,hr.indexFrame,hr.realFrame⟩

theorem exists_uniform_caller : ∃code : Program,∃C : ℕ,∀(before after : Program)(stop : Instruction)
    (m b source output : ℕ)(initial : MachineState),initial.pc=before.length →
    initial.indices 66000=m → initial.indices 66001=b → initial.indices 66002=source →
    initial.indices 66003=output → source+2*m*b ≤ output →
    ∃ticks final,execute (embedProgram before code after stop) ticks initial=some final ∧
      (embedProgram before code after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address 8 ∧ Result m b source output initial final ∧
      ticks ≤ C*(m+1)*(b+1) ∧ (0<m → 0<b → ticks ≤ C*m*b) := by
  refine ⟨packingProgram,100,?_⟩
  intro before after stop m b source output initial hp hm hb hs ho hsep
  obtain ⟨ticks,final,he,hf,hpc,hr,ht⟩:=packingProgram_in_caller before after stop m b source output initial
    hp hm hb hs ho hsep
  exact ⟨ticks,final,he,hf,hpc,hr,ht.trans (packingClock_le_all m b),
    fun hm hb=>ht.trans (packingClock_le_volume m b hm hb)⟩

end NLAQuotientPolynomialPackingCaller
