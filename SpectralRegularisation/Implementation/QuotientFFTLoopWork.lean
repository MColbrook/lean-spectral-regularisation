module

public import SpectralRegularisation.Implementation.QuotientFFTStepWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTLoop
open DeterministicSpectralRegularisation NLARootFFTIndexPrimitives
open NLAQuotientFFTProgram NLAQuotientFFTCached NLAQuotientFFTInvariant NLAQuotientFFTStep
open NLAQuotientFFTActualProgram

def fftClock (ell D : ℕ) : ℕ := ell*(200*((2^ell)*D)+52)+3*ell+36

theorem loop_execution (ell D step source arena : ℕ) (initial s : MachineState)
    (hp : s.pc=address halvingProgram powerProgram 3) (hD0 : 0 < D)
    (hD : 0 < ell → step*(2^(ell-1))=D) (hSource : source+bufferSpan ell D ≤ arena)
    (hStart : ∃current dest other,RunInvariant ell D step source arena initial 0 current dest other s) :
    ∃ticks,∃f,∃current,∃dest,∃other,execute code ticks s=some f ∧
      f.pc=address halvingProgram powerProgram 10 ∧
      RunInvariant ell D step source arena initial ell current dest other f ∧
      ticks ≤ ell*(200*((2^ell)*D)+52)+1 := by
  let Inv:=fun stage u=>∃current dest other,RunInvariant ell D step source arena initial stage current dest other u
  obtain ⟨current,dest,other,hReady⟩:=hStart
  have hBody : ∀(stage : ℕ)(u : MachineState),stage < ell → u.pc=address halvingProgram powerProgram 3 →
      u.indices 63105=stage → u.indices 63100=ell → u.indices 63191=1 → Inv stage u →
      ∃ticks,∃v,execute code ticks {u with pc:=address halvingProgram powerProgram 4}=some v ∧
        ticks ≤ 200*((2^ell)*D)+50 ∧ v.pc=address halvingProgram powerProgram 9 ∧
        v.indices 63105=stage ∧ v.indices 63100=ell ∧ v.indices 63191=1 ∧
        Inv (stage+1) (countedLoopBump v 63105 63191 (address halvingProgram powerProgram 3)) := by
    intro stage u hs _ _ _ _ hu
    obtain ⟨cur,out,spare,h⟩:=hu
    obtain ⟨ticks,v,he,hc,hp,hstage,heIl,hOne,hNext⟩:=body_execution ell D step source arena
      stage cur out spare initial {u with pc:=address halvingProgram powerProgram 4} rfl hs hD0
      (hD (by omega)) hSource
      (pc_invariant ell D step source arena stage cur out spare
        (address halvingProgram powerProgram 4) initial u h)
    exact ⟨ticks,v,he,hc,hp,hstage,heIl,hOne,out,spare,out,hNext⟩
  obtain ⟨ticks,f,he,hpc,_counter,_limit,_one,hfin,hclock⟩:=
    countedLoop_execution code 63105 63100 63191
      (address halvingProgram powerProgram 3) (address halvingProgram powerProgram 4)
      (address halvingProgram powerProgram 9) (address halvingProgram powerProgram 10)
      ell (200*((2^ell)*D)+50) (by decide) (by decide)
      (guard_instruction halvingProgram powerProgram) (bump_instruction halvingProgram powerProgram)
      Inv hBody ell 0 s (by omega) hp hReady.cached.counter_eq hReady.cached.exponent_eq
      hReady.cached.one_eq ⟨current,dest,other,hReady⟩
  obtain ⟨cur,out,spare,hFinal⟩:=hfin
  have hFinal' : RunInvariant ell D step source arena initial ell cur out spare f :=
    ⟨cached_transfer _ _ _ _ _ _ _ _ _ _ _ _ {f with pc:=address halvingProgram powerProgram 3} f
      hFinal.cached (fun _ _=>rfl),hFinal.upper,hFinal.buffers,hFinal.sourcePosition,hFinal.values,
      hFinal.memoryFrame,hFinal.indexFrame,hFinal.realFrame⟩
  exact ⟨ticks,f,cur,out,spare,he,hpc,hFinal',by simpa only [Nat.add_assoc] using hclock⟩

theorem fftClock_le_volume (ell D : ℕ) (hD : 0 < D) :
    fftClock ell D ≤ 300*((2^ell)*D)*(ell+1) := by
  have hp0 : 0 < (2^ell)*D:=by positivity
  have hp : 1 ≤ (2^ell)*D:=by omega
  have hm:=Nat.mul_le_mul_left ell hp
  unfold fftClock
  nlinarith only [hp,hm]

end NLAQuotientFFTLoop
