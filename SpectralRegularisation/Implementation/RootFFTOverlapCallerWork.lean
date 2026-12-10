module

public import SpectralRegularisation.Implementation.RootFFTOverlapRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootFFTOverlapDecoder
open DeterministicSpectralRegularisation

theorem decoderProgram_in_caller (before after : Program) (stop : Instruction)
    (L b source output : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (h : InputData L b source output s) :
    ∃ticks,∃f,execute (embedProgram before decoderProgram after stop) ticks s=some f ∧
      (embedProgram before decoderProgram after stop)[f.pc]?=some stop ∧
      f.pc=before.length+65 ∧ ticks ≤ 100*L*(b+1) ∧
      Result L b source output s f := by
  let initial : MachineState:={s with pc:=0}
  have hi : InputData L b source output initial :=
    ⟨h.lengthWord,h.blockWord,h.sourceWord,h.outputWord,h.positive,h.separation⟩
  obtain ⟨ticks,f,he,hh,hpc,ht,hr⟩:=
    decoderProgram_correct L b source output initial rfl hi
  have hs : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hec:=embedProgram_execute before decoderProgram after stop ticks initial f he
  rw [hs] at hec
  refine ⟨ticks,relocateState before.length f,hec,
    embedProgram_halt_target before decoderProgram after stop f hh,
    congrArg (before.length+·) hpc,ht,?_⟩
  exact ⟨hr.values,hr.memoryFrame,hr.indexFrame,hr.realFrame⟩

theorem decoderProgram_uniform :
    ∃p : Program,∀L b source output (s : MachineState),
      s.pc=0 → InputData L b source output s →
      ∃ticks,∃f,execute p ticks s=some f ∧ Halted p f ∧
        ticks ≤ 100*L*(b+1) ∧ Result L b source output s f := by
  refine ⟨decoderProgram,?_⟩
  intro L b source output s hp h
  obtain ⟨ticks,f,he,hh,hpc,ht,hr⟩:=
    decoderProgram_correct L b source output s hp h
  exact ⟨ticks,f,he,hh,ht,hr⟩

end NLARootFFTOverlapDecoder
end
