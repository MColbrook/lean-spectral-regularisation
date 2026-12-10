module

public import SpectralRegularisation.Implementation.QuotientProductShapeRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductShapeCaller
open DeterministicSpectralRegularisation
open NLAQuotientProductShapeProgram NLAQuotientProductShapeCached
open NLAQuotientProductShapeEffects NLAQuotientProductShapeRoot

theorem shapeProgram_length : shapeProgram.length=76 := by decide

theorem shapeProgram_in_caller (before after : Program) (stop : Instruction)
    (h arena : ℕ) (initial : MachineState) (hp : initial.pc=before.length)
    (hh : initial.indices 73100=h) (ha : initial.indices 73102=arena) :
    ∃final,execute (embedProgram before shapeProgram after stop) (shapeClock h) initial=some final ∧
      (embedProgram before shapeProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address 9 ∧ Result h arena final ∧ Effect initial final := by
  obtain ⟨z,he,hhz,hpc,hr,hf⟩:=shapeProgram_correct h arena {initial with pc:=0} rfl hh ha
  have hStart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hp]
  refine ⟨relocateState before.length z,?_,embedProgram_halt_target before shapeProgram after stop z hhz,
    by change before.length+z.pc=_;rw [hpc],?_,?_⟩
  · have hx:=embedProgram_execute before shapeProgram after stop (shapeClock h) {initial with pc:=0} z he
    rw [hStart] at hx
    exact hx
  · exact result_transfer h arena z _ hr (fun _ _=>rfl)
  · exact ⟨hf.memory_eq,hf.reals_eq,hf.indexFrame⟩

theorem exists_uniform_caller : ∃code : Program,∃C : ℕ,∀(before after : Program)(stop : Instruction)
    (h arena : ℕ)(initial : MachineState),initial.pc=before.length →
    initial.indices 73100=h → initial.indices 73102=arena →
    ∃ticks final,execute (embedProgram before code after stop) ticks initial=some final ∧
      (embedProgram before code after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address 9 ∧ Result h arena final ∧ Effect initial final ∧
      ticks ≤ C*(h+1) := by
  refine ⟨shapeProgram,100,?_⟩
  intro before after stop h arena initial hp hh ha
  obtain ⟨final,he,hf,hpc,hr,hm⟩:=shapeProgram_in_caller before after stop h arena initial hp hh ha
  exact ⟨shapeClock h,final,he,hf,hpc,hr,hm,shapeClock_bound h⟩

end NLAQuotientProductShapeCaller
