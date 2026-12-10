module

public import SpectralRegularisation.Implementation.LocalIterationCauchyMatrixInnerWork

@[expose] public section

/-! Actual outer rows, including empty rectangular ranks. Every entered
row resets the right counter, executes the proved inner loop and advances
the left counter. No runtime dimension equality or trace is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyMatrixOuter
open DeterministicSpectralRegularisation
  NLALocalIterationCauchyWeightsData NLALocalIterationCauchyMatrixData
  NLALocalIterationCauchyMatrixProgram NLALocalIterationCauchyMatrixCache
  NLALocalIterationCauchyMatrixSetup NLALocalIterationCauchyMatrixPrefix

theorem outer_step (initial before : MachineState) (α β e : ℕ)
    (hp : before.pc=address 1) (hb : SourcesBefore initial) (ha : Away initial)
    (hc : Cache initial α β e before) (hPrefix : Prefix initial e before)
    (hα : α<leftRank initial) (hFlat : e=α*rightRank initial) :
    ∃ ticks after,execute matrixProgram ticks before=some after ∧ after.pc=address 1 ∧
      ticks ≤ rightRank initial*(NLALocalIterationCauchyEntryProgram.clock
        (order initial) (queries initial)+8)+6 ∧
      Cache initial (α+1) (rightRank initial) (e+rightRank initial) after ∧
      Prefix initial (e+rightRank initial) after := by
  let guarded:=outerGuard before
  have hpGuard : guarded.pc=address 2:=by
    simp [guarded,outerGuard,hc.leftRow,hc.leftRank,hα]
  have hcGuard : Cache initial α β e guarded:=hc.transfer (fun _ _=>rfl)
  have hPrefixGuard : Prefix initial e guarded:=
    hPrefix.transport rfl (fun _ _ _ _=>rfl) (fun _ _=>rfl)
  let ready:=prepared 2 3 resetAssignments guarded
  have hcReady : Cache initial α 0 e ready:=NLALocalIterationCauchyMatrixSetup.Cache.reset hcGuard
  have hPrefixReady : Prefix initial e ready:=hPrefixGuard.prepared resetAssignments (by simp)
  have heReset : execute matrixProgram 2 guarded=some ready:=
    setup_execution 2 3 resetAssignments (by decide) rfl guarded hpGuard
  obtain ⟨ti,done,heInner,hpInner,htInner,hcInner,hPrefixInner⟩:=
    NLALocalIterationCauchyMatrixInner.inner_iterate initial hb ha α hα (rightRank initial)
      0 e ready (by omega) rfl hcReady hPrefixReady (by simpa only [Nat.add_zero] using hFlat)
  let after:=prepared 6 1 outerAssignments done
  have hcAfter : Cache initial (α+1) (rightRank initial) (e+rightRank initial) after:=NLALocalIterationCauchyMatrixSetup.Cache.outer hcInner
  have hPrefixAfter : Prefix initial (e+rightRank initial) after:=
    hPrefixInner.prepared outerAssignments (by simp)
  have heOuter : execute matrixProgram 2 done=some after:=
    setup_execution 6 1 outerAssignments (by decide) rfl done hpInner
  have heAll : execute matrixProgram (1+2+ti+2) before=some after:=by
    rw [execute_add,execute_add,execute_add,outer_guard_execute before hp,Option.bind_some,
      heReset,Option.bind_some,heInner,Option.bind_some,heOuter]
  exact ⟨1+2+ti+2,after,heAll,rfl,by omega,hcAfter,hPrefixAfter⟩

theorem outer_iterate (initial : MachineState) (hb : SourcesBefore initial) (ha : Away initial)
    (remaining : ℕ) :
    ∀ (α β e : ℕ) (before : MachineState),α+remaining=leftRank initial →
      before.pc=address 1 → Cache initial α β e before → Prefix initial e before →
      e=α*rightRank initial →
    ∃ ticks after βfinal,execute matrixProgram ticks before=some after ∧ after.pc=address 7 ∧
      ticks ≤ remaining*(rightRank initial*(NLALocalIterationCauchyEntryProgram.clock
        (order initial) (queries initial)+8)+6)+1 ∧
      Cache initial (leftRank initial) βfinal (e+remaining*rightRank initial) after ∧
      Prefix initial (e+remaining*rightRank initial) after := by
  induction remaining with
  | zero =>
    intro α β e before hEnd hp hc hPrefix hFlat
    have hα : α=leftRank initial:=by omega
    subst α
    let after:=outerGuard before
    have hpAfter : after.pc=address 7:=by
      simp [after,outerGuard,hc.leftRow,hc.leftRank]
    have hcAfter : Cache initial (leftRank initial) β e after:=hc.transfer (fun _ _=>rfl)
    have hPrefixAfter : Prefix initial e after:=
      hPrefix.transport rfl (fun _ _ _ _=>rfl) (fun _ _=>rfl)
    refine ⟨1,after,β,outer_guard_execute before hp,hpAfter,by simp,?_,?_⟩
    · simpa only [Nat.zero_mul,Nat.add_zero] using hcAfter
    · simpa only [Nat.zero_mul,Nat.add_zero] using hPrefixAfter
  | succ remaining ih =>
    intro α β e before hEnd hp hc hPrefix hFlat
    have hα : α<leftRank initial:=by omega
    obtain ⟨t1,next,he1,hp1,ht1,hc1,hPrefix1⟩:=
      outer_step initial before α β e hp hb ha hc hPrefix hα hFlat
    have hFlatNext : e+rightRank initial=(α+1)*rightRank initial:=by
      rw [Nat.add_mul,Nat.one_mul]
      omega
    obtain ⟨t2,after,βfinal,he2,hp2,ht2,hc2,hPrefix2⟩:=
      ih (α+1) (rightRank initial) (e+rightRank initial) next (by omega)
        hp1 hc1 hPrefix1 hFlatNext
    have heAll : execute matrixProgram (t1+t2) before=some after:=by
      rw [execute_add,he1,Option.bind_some,he2]
    have hClock : t1+t2 ≤ (remaining+1)*(rightRank initial*
        (NLALocalIterationCauchyEntryProgram.clock (order initial) (queries initial)+8)+6)+1:=by
      rw [Nat.add_mul]
      omega
    have hCount : e+rightRank initial+remaining*rightRank initial=
        e+(remaining+1)*rightRank initial:=by ring
    refine ⟨t1+t2,after,βfinal,heAll,hp2,hClock,?_,?_⟩
    · simpa only [hCount] using hc2
    · simpa only [hCount] using hPrefix2

end NLALocalIterationCauchyMatrixOuter
end

