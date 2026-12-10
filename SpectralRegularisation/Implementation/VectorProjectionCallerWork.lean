module

public import SpectralRegularisation.Implementation.VectorProjectionRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorProjectionCaller
open DeterministicSpectralRegularisation
open NLAVectorProjectionProgram NLAVectorProjectionRoot

theorem projectionProgram_in_caller (before after : Program) (stop : Instruction)
    (count u reference residual : ℕ) (initial : MachineState)
    (hp : initial.pc=before.length)
    (h : NLAVectorProjectionDotData.Inputs count u reference residual initial)
    (hUF : u+2*count ≤ reference ∨ reference+2*count ≤ u)
    (hUV : u+2*count ≤ residual ∨ residual+2*count ≤ u)
    (hFV : reference+2*count ≤ residual ∨ residual+2*count ≤ reference) :
    ∃ ticks final,execute (embedProgram before projectionProgram after stop) ticks initial=some final ∧
      (embedProgram before projectionProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+62 ∧ ticks ≤ 44*count+18 ∧
      Result count u reference residual initial final := by
  let start : MachineState := {initial with pc:=0}
  have hi : NLAVectorProjectionDotData.Inputs count u reference residual start :=
    ⟨h.count_eq,h.u_eq,h.reference_eq,h.residual_eq⟩
  obtain ⟨ticks,raw,he,hh,hpraw,hclock,hd⟩ := projectionProgram_correct
    count u reference residual start rfl hi hUF hUV hFV
  have hs : relocateState before.length start=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hp]
  have hex := embedProgram_execute before projectionProgram after stop ticks start raw he
  rw [hs] at hex
  refine ⟨ticks,relocateState before.length raw,hex,
    embedProgram_halt_target before projectionProgram after stop raw hh,?_,hclock,?_⟩
  · simpa only [relocateState] using congrArg (before.length+·) hpraw
  · exact ⟨⟨hd.count_eq,hd.u_eq,hd.reference_eq,hd.residual_eq⟩,
      hd.realPart,hd.imagPart,hd.norm,hd.positive_norm,hd.words,hd.u_words,hd.reference_words,
      hd.memory,hd.indices,hd.reals⟩

end NLAVectorProjectionCaller
end
