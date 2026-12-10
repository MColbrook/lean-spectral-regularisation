module

public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsRowExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsPrefixWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsStateFramesWork

@[expose] public section

/-! Charged one-counter loop from its actual initial counter to n.
The invariant contains only the raw-input cache and already constructed
prefix, and all zero-dimensional cases remain present. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatisticsLoop
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLALocalIterationCandidateStatisticsProgram NLALocalIterationCandidateStatisticsData
open NLALocalIterationCandidateStatisticsCache NLALocalIterationCandidateStatisticsPrefix
open NLALocalIterationCandidateStatisticsGeometry NLALocalIterationCandidateStatisticsRowExecution
open NLALocalIterationCandidateStatisticsStateFrames

theorem loop_correct (initial : MachineState)
    (hY : initial.indices 16+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (remaining : ℕ) (e : ℕ) (t : MachineState)
    (hCount : e+remaining=initial.indices 0) (hpc : t.pc=address 2)
    (hc : Cache initial e t) (hp : Prefix initial e t) :
    ∃ final,execute statisticsProgram (remaining*(bodyClock (initial.indices 0)+4)+1) t=some final ∧
      final.pc=address 5 ∧ Cache initial (initial.indices 0) final ∧ Prefix initial (initial.indices 0) final := by
  induction remaining generalizing e t with
  | zero =>
    have he : e=initial.indices 0:=by omega
    have hGuard : (guarded t).pc=address 5 := by
      simp only [guarded,hc.counter,hc.n]
      rw [ite_eq_right (by omega)]
    refine ⟨guarded t,?_,hGuard,?_,?_⟩
    · simpa only [Nat.zero_mul,Nat.zero_add] using guard_execute t hpc
    · rw [←he]
      exact {hc with}
    · rw [←he]
      exact {hp with}
  | succ remaining ih =>
    let n:=initial.indices 0
    let B:=initial.indices 31
    have he : e<n:=by omega
    let g:=guarded t
    have hgpc : g.pc=address 3 := by
      simp only [g,guarded,hc.counter,hc.n]
      rw [ite_eq_left he]
    have hcg : Cache initial e {g with pc:=0}:=by exact {hc with}
    have hRowInputs:=NLALocalIterationCandidateStatisticsCache.Cache.row_inputs hcg
    have hSource:=source_before_alpha n (initial.indices 16) B hY
    obtain ⟨raw,heRow,hhRow,_,hRow⟩:=row_correct {g with pc:=0} rfl hRowInputs he
      hSource.1 hSource.2 (by rfl) (by rfl)
    let v:=callResult 3 4 raw
    have heBody:=execute_call 3 4 bodyProgram (by decide) rfl g raw hgpc (bodyClock n) heRow hhRow
    have hRv : RowResult n (transposeBase n B) (initial.indices 16) (alphaBase n B)
        (betaBase n B) (pairingBase n B) e t v :=
      row_guard_input (row_call_result 3 4 hRow)
    have hcv : Cache initial e v:=NLALocalIterationCandidateStatisticsCache.Cache.transfer hc hRv.protected_indices
    have hpv : Prefix initial (e+1) v:=prefix_after_row hp he hY hRv
    let a:=prepared 4 2 advanceAssignments v
    have heAdvance:=setup_execution 4 2 advanceAssignments (by decide) rfl v rfl
    change execute statisticsProgram 2 v=some a at heAdvance
    have hca : Cache initial (e+1) a:=NLALocalIterationCandidateStatisticsCache.Cache.advance hcv
    have hpa : Prefix initial (e+1) a:=prefix_advance hpv
    obtain ⟨final,heRest,hfpc,hfc,hfp⟩:=ih (e+1) a (by omega) rfl hca hpa
    have heStep : execute statisticsProgram (bodyClock n+4) t=some a := by
      have heGuard:=guard_execute t hpc
      have hAll : execute statisticsProgram (1+(bodyClock n+1+2)) t=some a := by
        rw [execute_add,heGuard,Option.bind_some,execute_add,heBody,Option.bind_some]
        exact heAdvance
      have hClock : bodyClock n+4=1+(bodyClock n+1+2) := by omega
      rw [hClock]
      exact hAll
    refine ⟨final,?_,hfpc,hfc,hfp⟩
    have hClock : (remaining+1)*(bodyClock n+4)+1=
        (bodyClock n+4)+(remaining*(bodyClock n+4)+1) := by ring
    change execute statisticsProgram ((remaining+1)*(bodyClock n+4)+1) t=some final
    rw [hClock,execute_add,heStep,Option.bind_some]
    exact heRest

end NLALocalIterationCandidateStatisticsLoop
end
