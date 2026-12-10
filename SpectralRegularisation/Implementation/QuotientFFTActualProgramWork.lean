module

public import SpectralRegularisation.Implementation.QuotientFFTCallsWork
public import SpectralRegularisation.Implementation.RootFFTIndexHalvingWork
public import SpectralRegularisation.Implementation.RootFFTIndexPowerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTActualProgram
open DeterministicSpectralRegularisation NLARootFFTIndexPrimitives
open NLAQuotientFFTProgram NLAQuotientFFTCalls

def code : Program := fftProgram halvingProgram powerProgram

theorem code_length : code.length=147 := by
  have hh : halvingProgram.length=9:=rfl
  have hp : powerProgram.length=8:=rfl
  simp [code,fftProgram,List.range_succ,block,call,NLANaturalIndexCode.program_length,
    setupAssignments,allocationAssignments,halfAssignments,stageAssignments,advanceAssignments,
    returnAssignments,hh,hp,NLAQuotientFFTStageRoot.stageCode_length]

theorem half_call (s : MachineState) (hp : s.pc=address halvingProgram powerProgram 5) :
    ∃f,execute code (3*(s.indices 62200/2)+7) s=some f ∧
      f.pc=address halvingProgram powerProgram 6 ∧
      f.indices 62201=s.indices 62200/2 ∧ f.indices 62202=s.indices 62200%2 ∧
      f.memory=s.memory ∧ f.registers=s.registers ∧
      (∀i,i < 62201 ∨ 62206 ≤ i → f.indices i=s.indices i) := by
  obtain ⟨f,he,hh,_hpc,hq,hr,hm,hregs,hindices⟩:=halvingProgram_correct {s with pc:=0} rfl
  have hRun:=execute_call halvingProgram powerProgram 5 6 halvingProgram (by decide) rfl s f hp
    (3*(s.indices 62200/2)+6) he hh
  refine ⟨callResult halvingProgram powerProgram 5 6 f,?_,rfl,hq,hr,hm,hregs,hindices⟩
  simpa only [code,Nat.add_assoc] using hRun

theorem power_call (s : MachineState) (hp : s.pc=address halvingProgram powerProgram 1) :
    ∃f,execute code (3*s.indices 62300+6) s=some f ∧
      f.pc=address halvingProgram powerProgram 2 ∧
      f.indices 62301=2^s.indices 62300 ∧ f.indices 62302=s.indices 62300 ∧
      f.memory=s.memory ∧ f.registers=s.registers ∧
      (∀i,i < 62301 ∨ 62305 ≤ i → f.indices i=s.indices i) := by
  obtain ⟨f,he,hh,_hpc,hq,hr,hm,hregs,hindices⟩:=powerProgram_correct {s with pc:=0} rfl
  have hRun:=execute_call halvingProgram powerProgram 1 2 powerProgram (by decide) rfl s f hp
    (3*s.indices 62300+5) he hh
  refine ⟨callResult halvingProgram powerProgram 1 2 f,?_,rfl,hq,hr,hm,hregs,hindices⟩
  simpa only [code,Nat.add_assoc] using hRun

theorem stage_call (D M g step source output : ℕ) (s : MachineState)
    (hp : s.pc=address halvingProgram powerProgram 7)
    (hD : s.indices 55100=D) (hM : s.indices 55101=M) (hg : s.indices 55102=g)
    (hs : s.indices 55103=step) (hsrc : s.indices 55104=source) (hout : s.indices 55105=output)
    (hcap : step*(g*M) ≤ D)
    (hsep : source+NLAQuotientFFTStageGeometry.bufferWords D M g ≤ output ∨
      output+NLAQuotientFFTStageGeometry.bufferWords D M g ≤ source) :
    ∃ticks,∃f,execute code (ticks+1) s=some f ∧ f.pc=address halvingProgram powerProgram 8 ∧
      ticks ≤ NLAQuotientFFTStageOuterLoop.stageClock D M g ∧
      NLAQuotientFFTStageRoot.Result D M g step source output s f := by
  obtain ⟨ticks,f,he,hh,hclock,hf⟩:=NLAQuotientFFTStageRoot.stageCode_correct
    D M g step source output {s with pc:=0} rfl hD hM hg hs hsrc hout hcap hsep
  have hRun:=execute_call halvingProgram powerProgram 7 8 NLAQuotientFFTStageRoot.stageCode
    (by decide) rfl s f hp ticks he hh
  refine ⟨ticks,callResult halvingProgram powerProgram 7 8 f,hRun,rfl,hclock,?_⟩
  exact ⟨hf.plus,hf.minus,hf.memoryFrame,hf.indexFrame,hf.realFrame⟩

end NLAQuotientFFTActualProgram
