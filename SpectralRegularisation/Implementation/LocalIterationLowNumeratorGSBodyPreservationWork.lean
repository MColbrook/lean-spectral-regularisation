module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSStepWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSOutcomeExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSFramesWork

@[expose] public section

/-! Actual body execution preserves the reviewed invariant after the
actual increment. All execution, source/flag meanings, finite outcomes and
physical frames are constructed; no body-preservation oracle is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorGSBodyPreservation
open DeterministicSpectralRegularisation
open NLALocalIterationLowNumeratorGSData NLALocalIterationLowNumeratorCore
open NLALocalIterationLowNumeratorGSBodyProgram NLALocalIterationLowNumeratorFactorization

theorem body_preserves (original : MachineState) (e : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hOld : Invariant original e initial) (he : e < original.indices 1)
    (hSource : original.indices 15+2*(original.indices 0*original.indices 1) <= original.indices 31) :
    ∃ ticks final,execute bodyProgram ticks initial=some final ∧ Halted bodyProgram final ∧
      ticks <= clock (original.indices 0) (original.indices 1) ∧ Core original e 0 final ∧
      Invariant original (e+1) (countedLoopBump final 119016 119094 0) := by
  have hFlags : ∀ k : Fin (original.indices 1),0 <= initial.memory
      (NLALocalIterationLowNumeratorLayout.norms (original.indices 0) (original.indices 1) (original.indices 31)+k.val) := by
    intro k
    change 0 <= flags original initial k
    rw [hOld.flags_actual k]
    exact columnSquare_nonneg _ k
  obtain ⟨ticks,final,heBody,hh,ht,hBody⟩:=NLALocalIterationLowNumeratorGSBodyExecution.bodyProgram_correct
    original e 0 initial hp hOld.core he hSource hFlags
  have hPrefix : ∀ a,a < original.indices 31 → initial.memory a=original.memory a:=fun a ha=>hOld.memory a (Or.inl ha)
  have hOut:=NLALocalIterationLowNumeratorGSOutcomeExecution.outcome hBody he hOld.flags_actual hPrefix hSource
  obtain ⟨hm,hi,hr⟩:=NLALocalIterationLowNumeratorGSFrames.body_frame hBody he
  exact ⟨ticks,final,heBody,hh,ht,hBody.core,NLALocalIterationLowNumeratorGSStep.step hOld he hBody.core hOut hm hi hr 0⟩

end NLALocalIterationLowNumeratorGSBodyPreservation
end
