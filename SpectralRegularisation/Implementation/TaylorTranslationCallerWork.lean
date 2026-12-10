module

/- The complete ordinary Taylor trace embedded in an arbitrary caller.
   The continuation is fetched and has not yet executed. -/
public import SpectralRegularisation.Implementation.TaylorTranslationExecutionWork

@[expose] public section

noncomputable section
namespace NLATaylorTranslationCaller
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
open NLATaylorTranslationProgram NLATaylorTranslationSetup NLATaylorTranslationExecution

theorem translationProgram_in_caller (before after : Program) (stop : Instruction)
    (radix m source arena : ℕ) (hRadix : 2 ≤ radix)
    (p : ℂ[X]) (c : ℂ) (hDegree : p.natDegree ≤ m) (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=before.length) (hN : initial.indices 0=m+1)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hCenter : (⟨initial.registers 0,initial.registers 1⟩:ℂ)=c)
    (hWords : ∀ i < m+1, readComplex initial.memory source i=p.coeff i) :
    ∃ ticks final, execute (embedProgram before (translationProgram radix) after stop) ticks initial=some final ∧
      (embedProgram before (translationProgram radix) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address radix 7 ∧
      final.indices 0=m+1 ∧ final.indices 15=source ∧ final.indices 17=arena ∧
      (taylor c p).natDegree ≤ m ∧
      (∀ i < m+1, readComplex final.memory source i=(taylor c p).coeff i) ∧
      (∀ x, (x < source ∨ source+2*(m+1) ≤ x) →
        (x < arena ∨ workspaceEnd radix (m+1) arena ≤ x) → final.memory x=initial.memory x) ∧
      (∀ r, 3610 ≤ r → final.indices r=initial.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r=initial.registers r) ∧ ticks ≤ clock radix m := by
  let start : MachineState := {initial with pc := 0}
  obtain ⟨ticks,result,he,hh,hp,hCount,hSourceF,hArenaF,hDegreeF,hCoeffs,hMemory,hIndices,hRegisters,hClock⟩ :=
    translationProgram_correct radix m source arena hRadix p c hDegree hSeparate start rfl
      hN hSource hArena hCenter hWords
  have hStart : relocateState before.length start=initial := by
    change {initial with pc := before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before (translationProgram radix) after stop ticks start result he
  rw [hStart] at hTrace
  exact ⟨ticks,relocateState before.length result,hTrace,
    embedProgram_halt_target before (translationProgram radix) after stop result hh,
    by change before.length+result.pc=_;rw [hp],hCount,hSourceF,hArenaF,hDegreeF,
    hCoeffs,hMemory,hIndices,hRegisters,hClock⟩

end NLATaylorTranslationCaller
end
