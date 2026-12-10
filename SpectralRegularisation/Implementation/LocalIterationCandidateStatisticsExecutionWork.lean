module

public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsPreludeWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsLoopWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsReturnWork

@[expose] public section

/-! Complete charged execution from two raw square word spans. All
intermediate states and values are obtained from the literal program.
The raw paired statistics are exact, unnormalized and quadratic. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatisticsExecution
open DeterministicSpectralRegularisation
open NLALocalIterationCandidateStatisticsProgram NLALocalIterationCandidateStatisticsData
open NLALocalIterationCandidateStatisticsPrelude NLALocalIterationCandidateStatisticsLoop
open NLALocalIterationCandidateStatisticsReturn

theorem statisticsProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hX : initial.indices 15+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hY : initial.indices 16+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    ∃ ticks final,execute statisticsProgram ticks initial=some final ∧ Halted statisticsProgram final ∧
      final.pc=address 6 ∧ ticks ≤ clock (initial.indices 0) ∧ Result initial final := by
  let n:=initial.indices 0
  obtain ⟨tp,p,heP,hpcP,htP,hcP,hpP⟩:=prelude_correct initial hp hX
  obtain ⟨q,heQ,hpcQ,hcQ,hpQ⟩:=loop_correct initial hY n 0 p (by omega) hpcP hcP hpP
  obtain ⟨final,heR,hh,hpc,hr⟩:=return_correct initial q hpcQ hcQ hpQ
  refine ⟨tp+(n*(bodyClock n+4)+1)+25,final,?_,hh,hpc,?_,hr⟩
  · rw [execute_add,execute_add,heP,Option.bind_some,heQ,Option.bind_some]
    exact heR
  · change tp+(n*(bodyClock n+4)+1)+25 ≤
      NLAOrdinaryRectangularTransposeProgram.transposeClock n n+n*(bodyClock n+4)+68
    change tp ≤ NLAOrdinaryRectangularTransposeProgram.transposeClock n n+42 at htP
    omega

end NLALocalIterationCandidateStatisticsExecution
end
