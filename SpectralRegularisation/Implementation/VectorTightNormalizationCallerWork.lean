module

public import SpectralRegularisation.Implementation.VectorTightNormalizationRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorTightNormalizationCaller
open DeterministicSpectralRegularisation
open NLAVectorTightNormalizationProgram NLAVectorTightNormalizationRoot NLAVectorSquaredSumProgram

theorem normalizationProgram_in_caller (before after : Program) (stop : Instruction)
    (count source stride destination : ℕ) (initial : MachineState)
    (hp : initial.pc = before.length)
    (hc : initial.indices 59000 = count) (hs : initial.indices 59001 = source)
    (hstride : initial.indices 59002 = stride) (hdest : initial.indices 59600 = destination)
    (hStride : 1 ≤ stride)
    (hSeparate : destination+2*count ≤ source ∨ source+2*stride*count ≤ destination)
    (hPositive : 0 < value count stride source initial.memory) :
    ∃ ticks final,
      execute (embedProgram before normalizationProgram after stop) ticks initial = some final ∧
      (embedProgram before normalizationProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+address 7 ∧ ticks ≤ clock count ∧
      Result count source stride destination initial final := by
  let start : MachineState := {initial with pc:=0}
  obtain ⟨ticks,raw,hex,hh,hpraw,hclock,hd⟩ := normalizationProgram_correct
    count source stride destination start rfl hc hs hstride hdest hStride hSeparate hPositive
  have hstart : relocateState before.length start = initial := by
    change {initial with pc:=before.length+0} = initial
    rw [Nat.add_zero,←hp]
  have he := embedProgram_execute before normalizationProgram after stop ticks start raw hex
  rw [hstart] at he
  refine ⟨ticks,relocateState before.length raw,he,
    embedProgram_halt_target before normalizationProgram after stop raw hh,?_,hclock,?_⟩
  · simpa only [relocateState] using congrArg (before.length+·) hpraw
  · exact ⟨hd.countWord,hd.destinationWord,hd.selected_maximum,hd.first_positive,
      hd.second_positive,hd.scale_positive,hd.words,hd.squared_window,hd.norm_window,
      hd.memory,hd.indices,hd.reals⟩


end NLAVectorTightNormalizationCaller
end
