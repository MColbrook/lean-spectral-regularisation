module

public import SpectralRegularisation.Implementation.QuotientFFTLoopWork
public import SpectralRegularisation.Implementation.QuotientFFTSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTRoot
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode NLARootFFTIndexPrimitives
open NLAQuotientFFTProgram NLAQuotientFFTCalls NLAQuotientFFTCached
open NLAQuotientFFTInvariant NLAQuotientFFTLoop NLAQuotientFFTSetup NLAQuotientFFTActualProgram
open NLAQuotientFFTPrincipalRoot NLAQuotientFFTCoefficientCodec

structure Result (ell D step source arena : ℕ) (initial final : MachineState) : Prop where
  length : final.indices 0=2^ell
  dimension : final.indices 1=D
  stepWord : final.indices 2=step
  arenaWord : final.indices 16=arena
  endWord : final.indices 17=arenaEnd ell D arena
  endCopy : final.indices 18=arenaEnd ell D arena
  outputPlace : final.indices 15=source ∨ final.indices 15=arena ∨
    final.indices 15=arena+bufferSpan ell D
  values : ∀q,q < 2^ell → encoded D (fun i=>readComplex final.memory (final.indices 15) (q*D+i))=
    NLAQuotientFFTOrthogonality.transform (2^ell) ((quotientRoot ℂ D)^step)
      (coefficientClasses D source initial.memory) q
  memoryFrame : ∀x,x < arena ∨ arenaEnd ell D arena ≤ x → final.memory x=initial.memory x
  indexFrame : ∀i,64000 ≤ i → final.indices i=initial.indices i
  realFrame : ∀i,10 ≤ i → final.registers i=initial.registers i

/-- Complete actual finite transform, including power construction, halving,
all Stockham stages, buffer swaps and returned pointer. No supplied trace or root primitive. -/
theorem code_correct (ell D step source arena : ℕ) (s : MachineState) (hp : s.pc=0)
    (he : s.indices 63000=ell) (hD : s.indices 63001=D) (hs : s.indices 63002=step)
    (hsrc : s.indices 63003=source) (ha : s.indices 63004=arena)
    (hD0 : 0 < D) (hroot : 0 < ell → step*(2^(ell-1))=D)
    (hSource : source+bufferSpan ell D ≤ arena) :
    ∃ticks,∃final,execute code ticks s=some final ∧ Halted code final ∧
      ticks ≤ fftClock ell D ∧ Result ell D step source arena s final := by
  obtain ⟨ready,eReady,pReady,hReady⟩:=setup_execution_actual ell D step source arena s hp he hD hs hsrc ha
  obtain ⟨ticks,u,current,dest,other,heLoop,pLoop,hLoop,hClock⟩:=loop_execution ell D step source arena s ready
    pReady hD0 hroot hSource ⟨source,arena,arena+bufferSpan ell D,hReady⟩
  let final:=prepared halvingProgram powerProgram 10 11 returnAssignments u
  have eFinal : execute code 8 u=some final :=
    setup_execution halvingProgram powerProgram 10 11 returnAssignments (by decide) rfl u pLoop
  have hData : final.indices 0=2^ell ∧ final.indices 1=D ∧ final.indices 2=step ∧
      final.indices 15=current ∧ final.indices 16=arena ∧
      final.indices 17=arenaEnd ell D arena ∧ final.indices 18=arenaEnd ell D arena := by
    simpa only [final,prepared_indices,arenaEnd] using return_ready ell D step source arena (2^ell) ell
      (2^ell) (2^(ell-ell)) current dest other u hLoop.cached
  have hMemory : final.memory=u.memory:=prepared_memory halvingProgram powerProgram 10 11 returnAssignments u
  have hHalfRoot : 0 < ell → ((quotientRoot ℂ D)^step)^(2^(ell-1))= -1 := by
    intro hpos
    rw [←pow_mul,hroot hpos,quotientRoot_pow]
  have hValues (q : ℕ) (hq : q < 2^ell) :
      coefficientClasses D current u.memory q=
        NLAQuotientFFTOrthogonality.transform (2^ell) ((quotientRoot ℂ D)^step)
          (coefficientClasses D source s.memory) q := by
    apply NLAQuotientFFTStockham.final_transform ell ((quotientRoot ℂ D)^step)
      (coefficientClasses D source s.memory) (coefficientClasses D current u.memory) hHalfRoot
    · simpa only [Nat.sub_self,pow_zero] using hLoop.values
    · exact hq
  refine ⟨(3*ell+27)+ticks+8,final,?_,program_halted halvingProgram powerProgram final rfl,?_,
    hData.1,hData.2.1,hData.2.2.1,hData.2.2.2.2.1,hData.2.2.2.2.2.1,hData.2.2.2.2.2.2,?_,?_,?_,?_,?_⟩
  · rw [execute_add,execute_add,eReady,Option.bind_some,heLoop,Option.bind_some,eFinal]
  · unfold fftClock
    omega
  · rw [hData.2.2.2.1]
    rcases hLoop.sourcePosition with ⟨_hzero,hcur⟩|⟨_hpos,hcur⟩
    · exact Or.inl hcur
    · right
      rw [hcur]
      rcases hLoop.buffers with ⟨_hd,ho⟩|⟨_hd,ho⟩
      · exact Or.inr ho
      · exact Or.inl ho
  · intro q hq
    rw [hData.2.2.2.1,hMemory]
    exact hValues q hq
  · intro x hx
    exact (congrFun hMemory x).trans (hLoop.memoryFrame x hx)
  · intro i hi
    rw [prepared_indices]
    exact (assignments_high returnAssignments
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) u i hi).trans (hLoop.indexFrame i hi)
  · intro i hi
    exact (congrFun (prepared_reals halvingProgram powerProgram 10 11 returnAssignments u) i).trans
      (hLoop.realFrame i hi)

end NLAQuotientFFTRoot
