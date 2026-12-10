module

public import SpectralRegularisation.Implementation.FastL1RawDataWork
public import SpectralRegularisation.Implementation.FastL1RawComponentCallerWork

@[expose] public section

/-! Each of the four actual physical calls in the fixed raw controller,
including its return instruction and complete cache/layout frames. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RawPhaseStep
open DeterministicSpectralRegularisation NLAFastL1GeneratedPointMath NLAFastL1SweepCandidates NLAFastL1SweepOutputMath
  NLAFastL1RawProgram NLAFastL1RawData NLAFastL1RawComponentCaller

def phaseBefore (a b : Bool) : Program:=if b then (if a then beforeTT else beforeFT) else (if a then beforeTF else beforeFF)
def phaseAfter (a b : Bool) : Program:=if b then (if a then finishCode else afterFT) else (if a then afterTF else afterFF)
def phaseStart (a b : Bool) : ℕ:=if b then (if a then 1602 else 1093) else (if a then 584 else 75)
def phaseNext (a b : Bool) : ℕ:=if b then (if a then 2111 else 1602) else (if a then 1093 else 584)

theorem before_length (a b : Bool) : (phaseBefore a b).length=phaseStart a b:=by
  cases a <;> cases b <;> simp [phaseBefore,phaseStart,beforeFF_length,beforeTF_length,beforeFT_length,beforeTT_length]
theorem phase_embed (a b : Bool) : rawProgram=embedProgram (phaseBefore a b)
    (NLAFastL1PhaseProgram.phaseProgram a b) (phaseAfter a b) (.copy 0 0 (phaseNext a b)):=by
  cases a <;> cases b
  · exact phaseFF_embed
  · exact phaseFT_embed
  · exact phaseTF_embed
  · exact phaseTT_embed

theorem phase_step_correct (a b : Bool) (n source output D : ℕ) (original s : MachineState)
    (hp : s.pc=phaseStart a b) (hCached : Cached n source output original s)
    (hLayout : NLAFastL1PhaseData.Params n source output D s) (hSize : n ≤ 2^D) (hPower : 2^D ≤ 2*n)
    (hSpan : source+2*n ≤ output) (hWords : ∀ r,r<2*n → s.memory (source+r)=original.memory (source+r)) :
    ∃ ticks final,execute rawProgram ticks s=some final ∧ final.pc=phaseNext a b ∧
      Cached n source output original final ∧ NLAFastL1PhaseData.Params n source output D final ∧
      (∀ q,q<n → Result (score original.memory source (reflectionSign a) (reflectionSign b))
        (fun j=>s.memory (output+j)) (candidates n source original.memory (reflectionSign a) (reflectionSign b))
        q (final.memory (output+q))) ∧
      Frame n output s final ∧ ticks ≤ 1000*(n+1)*(D+1)+1 := by
  obtain ⟨t,result,hCall,hFetch,hResults,hOutside,hI,hR,hExact,hTime⟩:=
    phase_in_caller (phaseBefore a b) (phaseAfter a b) (.copy 0 0 (phaseNext a b)) a b n source output D
      original.memory s (by simpa only [before_length] using hp) hLayout hSize hPower hSpan hWords
  rw [←phase_embed a b] at hCall hFetch
  have hReturn:=return_execute (phaseNext a b) result hFetch
  let final : MachineState:={result with pc:=phaseNext a b}
  have hCacheF : Cached n source output original final:=cached_frame hCached
    (fun r hr=>hI r (phase_keeps_cache r hr))
  have hLayoutF : NLAFastL1PhaseData.Params n source output D final:=NLAFastL1PhaseData.params_frame hLayout hI
  have hFrame : Frame n output s final:=⟨hOutside,fun r hr=>hI r (phase_keeps_external r hr),hR⟩
  refine ⟨t+1,final,?_,rfl,hCacheF,hLayoutF,hResults,hFrame,by omega⟩
  rw [execute_add,hCall,Option.bind_some]
  exact hReturn

end NLAFastL1RawPhaseStep
end
