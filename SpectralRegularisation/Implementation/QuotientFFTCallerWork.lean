module

public import SpectralRegularisation.Implementation.QuotientFFTRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTCaller
open DeterministicSpectralRegularisation
open NLAQuotientFFTInvariant NLAQuotientFFTLoop NLAQuotientFFTActualProgram NLAQuotientFFTRoot

theorem code_in_caller (before after : Program) (stop : Instruction)
    (ell D step source arena : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (he : s.indices 63000=ell) (hD : s.indices 63001=D) (hs : s.indices 63002=step)
    (hsrc : s.indices 63003=source) (ha : s.indices 63004=arena)
    (hD0 : 0 < D) (hroot : 0 < ell → step*(2^(ell-1))=D)
    (hSource : source+bufferSpan ell D ≤ arena) :
    ∃ticks,∃final,execute (embedProgram before code after stop) ticks s=some final ∧
      (embedProgram before code after stop)[final.pc]?=some stop ∧ ticks ≤ fftClock ell D ∧
      ticks ≤ 300*((2^ell)*D)*(ell+1) ∧ Result ell D step source arena s final := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,f,heRun,hh,hclock,hf⟩:=code_correct ell D step source arena initial rfl
    he hD hs hsrc ha hD0 hroot hSource
  have hStart : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hRun:=embedProgram_execute before code after stop ticks initial f heRun
  rw [hStart] at hRun
  refine ⟨ticks,relocateState before.length f,hRun,
    embedProgram_halt_target before code after stop f hh,hclock,
    hclock.trans (fftClock_le_volume ell D hD0),?_⟩
  exact ⟨hf.length,hf.dimension,hf.stepWord,hf.arenaWord,hf.endWord,hf.endCopy,
    hf.outputPlace,hf.values,hf.memoryFrame,hf.indexFrame,hf.realFrame⟩

theorem exists_uniform_caller : ∃program : Program,program=code ∧
    ∀(before after : Program)(stop : Instruction)(ell D step source arena : ℕ)
      (s : MachineState),s.pc=before.length →
      s.indices 63000=ell → s.indices 63001=D → s.indices 63002=step →
      s.indices 63003=source → s.indices 63004=arena → 0 < D →
      (0 < ell → step*(2^(ell-1))=D) → source+bufferSpan ell D ≤ arena →
      ∃ticks,∃final,execute (embedProgram before program after stop) ticks s=some final ∧
        (embedProgram before program after stop)[final.pc]?=some stop ∧
        ticks ≤ fftClock ell D ∧ ticks ≤ 300*((2^ell)*D)*(ell+1) ∧
        Result ell D step source arena s final := by
  exact ⟨code,rfl,code_in_caller⟩

end NLAQuotientFFTCaller
