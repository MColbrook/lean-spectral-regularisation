module

public import SpectralRegularisation.Implementation.SourceRecoveryCacheWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceRecoveryFactorCall
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceRecoveryLayout NLASourceRecoveryCache NLARectangularCropRoot

def factorSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [program factorArguments]++NLASourceInverseFactorProgram.sources scheme

def factorClock (q R n w : ℕ) : ℕ :=
  NLASourceInverseFactorProgram.clock q R n (w+w)+9

/-- The prior computed Gram cache supplies the actual arguments. This
charged continuation materializes its inverse displacement factors and
preserves every live raw array below the derived rawStop. -/
theorem factor_call {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w y u v anchor : ℕ) (s : MachineState) (h : Caches n w y u v anchor s) :
    ∃ ticks final, ChainExecution (factorSources scheme) s ticks final ∧ ticks ≤ factorClock q R n w ∧
      readRect final.memory (leftProduct n w y u v anchor) n (w+w)=
        readRect s.memory anchor n n*readRect s.memory (NLASourceGramLayout.generatorLeft n w y u v anchor) n (w+w) ∧
      readRect final.memory (rightProduct n w y u v anchor) (w+w) n=
        readRect s.memory (NLASourceGramLayout.generatorRight n w y u v anchor) (w+w) n*readRect s.memory anchor n n ∧
      readRect final.memory (negativeLeft n w y u v anchor) n (w+w)=
        -(readRect s.memory anchor n n*readRect s.memory (NLASourceGramLayout.generatorLeft n w y u v anchor) n (w+w)) ∧
      Caches n w y u v anchor final ∧
      (∀ x<rawStop n w y u v anchor, final.memory x=s.memory x) ∧
      (∀ i, 9300 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  let ready := run factorArguments {s with pc:=0}
  have h0 := reset_cache n w y u v anchor s h
  have hArgs := factor_arguments_inputs n w y u v anchor {s with pc:=0} h0
  have hReadyCache := factor_arguments_cache n w y u v anchor {s with pc:=0} h0
  obtain ⟨heArgs,hhArgs,_⟩ := program_correct factorArguments {s with pc:=0} rfl
  have hK : anchor+2*n*n ≤ leftProduct n w y u v anchor := (raw_ends n w y u v anchor).2.2.2.2
  have hU : NLASourceGramLayout.generatorLeft n w y u v anchor+2*n*(w+w) ≤ leftProduct n w y u v anchor :=
    (raw_ends n w y u v anchor).2.1
  have hV : NLASourceGramLayout.generatorRight n w y u v anchor+2*(w+w)*n ≤ leftProduct n w y u v anchor := by
    convert (raw_ends n w y u v anchor).2.2.1 using 1 <;> dsimp [leftProduct,wideWords] <;> ring
  have hNext : leftProduct n w y u v anchor+2*n*(w+w) ≤ rightProduct n w y u v anchor := by rfl
  have hLast : rightProduct n w y u v anchor+2*(w+w)*n ≤ negativeLeft n w y u v anchor := by
    have he : rightProduct n w y u v anchor+2*(w+w)*n=negativeLeft n w y u v anchor := by
      dsimp [negativeLeft,wideWords]
      ring
    exact he.le
  obtain ⟨ticks,final,hTrace,ht,hLeft,hRight,hNegative,_,hm,hi,hr⟩ :=
    NLASourceInverseFactorTrace.factor_trace scheme hq n (w+w) anchor
      (NLASourceGramLayout.generatorLeft n w y u v anchor) (NLASourceGramLayout.generatorRight n w y u v anchor)
      (leftProduct n w y u v anchor) (rightProduct n w y u v anchor) (negativeLeft n w y u v anchor)
      ready hArgs hK hU hV hNext hLast
  have hAll := ChainExecution.cons (program factorArguments) _ s ready final 8 ticks heArgs hhArgs hTrace
  have hFinalCache : Caches n w y u v anchor final := cache_transfer_factors _ _ _ _ _ _ hReadyCache hi
  refine ⟨8+ticks+1,final,?_,by dsimp [factorClock];omega,?_,?_,?_,hFinalCache,?_,?_,?_⟩
  · convert hAll using 1 <;> first | rfl | omega
  · simpa only [ready,run_memory] using hLeft
  · simpa only [ready,run_memory] using hRight
  · simpa only [ready,run_memory] using hNegative
  · intro x hx
    exact (hm x hx).trans (congrFun (run_memory factorArguments {s with pc:=0}) x)
  · intro i hi'
    exact (hi i (by omega) (Or.inr (by omega))).trans (factor_arguments_frame {s with pc:=0} i hi')
  · intro i hi'
    exact (hr i hi').trans (congrFun (run_reals factorArguments {s with pc:=0}) i)

end NLASourceRecoveryFactorCall
