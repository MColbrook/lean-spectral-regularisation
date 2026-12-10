module

public import SpectralRegularisation.Implementation.LocalIterationCauchyMatrixCellPrefixWork

@[expose] public section

/-! Actual ordinary inner-loop execution. The proof counts guarded entry
calls and five-instruction advances; its remaining-count argument is
mathematical and does not alter the fixed runtime program. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyMatrixInner
open DeterministicSpectralRegularisation
  NLALocalIterationCauchyWeightsData NLALocalIterationCauchyMatrixData
  NLALocalIterationCauchyMatrixProgram NLALocalIterationCauchyMatrixCache
  NLALocalIterationCauchyMatrixSetup NLALocalIterationCauchyMatrixPrefix

theorem inner_step (initial before : MachineState) (α β e : ℕ)
    (hp : before.pc=address 3) (hb : SourcesBefore initial) (ha : Away initial)
    (hc : Cache initial α β e before) (hPrefix : Prefix initial e before)
    (hα : α<leftRank initial) (hβ : β<rightRank initial)
    (hFlat : e=α*rightRank initial+β) :
    ∃ ticks after,execute matrixProgram ticks before=some after ∧ after.pc=address 3 ∧
      ticks ≤ NLALocalIterationCauchyEntryProgram.clock (order initial) (queries initial)+8 ∧
      Cache initial α (β+1) (e+1) after ∧ Prefix initial (e+1) after := by
  let guarded:=innerGuard before
  have hGuarded : guarded.pc=address 4:=by
    simp [guarded,innerGuard,hc.rightRow,hc.rightRank,hβ]
  have hcGuard : Cache initial α β e guarded:=hc.transfer (fun _ _=>rfl)
  have hpGuard : Prefix initial e guarded:=
    hPrefix.transport rfl (fun _ _ _ _=>rfl) (fun _ _=>rfl)
  obtain ⟨tc,cell,heCell,hpCell,htCell,hCell⟩:=
    NLALocalIterationCauchyMatrixCell.cell_correct initial guarded α β e
      hGuarded hb ha hcGuard hpGuard hα hβ hFlat
  have hpCellPrefix : Prefix initial (e+1) cell:=
    NLALocalIterationCauchyMatrixCellPrefix.prefix_after_cell hpGuard hCell hα hβ hFlat
  let after:=prepared 5 3 advanceAssignments cell
  have hcAfter : Cache initial α (β+1) (e+1) after:=
    NLALocalIterationCauchyMatrixSetup.Cache.advance hCell.cache hCell.next_frontier
  have hpAfter : Prefix initial (e+1) after:=
    hpCellPrefix.prepared advanceAssignments (by simp)
  have heAdvance : execute matrixProgram 6 cell=some after:=
    setup_execution 5 3 advanceAssignments (by decide) rfl cell hpCell
  have heAll : execute matrixProgram (1+tc+6) before=some after:=by
    rw [execute_add,execute_add,inner_guard_execute before hp,Option.bind_some,
      heCell,Option.bind_some,heAdvance]
  exact ⟨1+tc+6,after,heAll,rfl,by omega,hcAfter,hpAfter⟩

theorem inner_iterate (initial : MachineState) (hb : SourcesBefore initial) (ha : Away initial)
    (α : ℕ) (hα : α<leftRank initial) (remaining : ℕ) :
    ∀ (β e : ℕ) (before : MachineState),β+remaining=rightRank initial →
      before.pc=address 3 → Cache initial α β e before → Prefix initial e before →
      e=α*rightRank initial+β →
    ∃ ticks after,execute matrixProgram ticks before=some after ∧ after.pc=address 6 ∧
      ticks ≤ remaining*(NLALocalIterationCauchyEntryProgram.clock
        (order initial) (queries initial)+8)+1 ∧
      Cache initial α (rightRank initial) (e+remaining) after ∧
      Prefix initial (e+remaining) after := by
  induction remaining with
  | zero =>
    intro β e before hEnd hp hc hPrefix hFlat
    have hβ : β=rightRank initial:=by omega
    subst β
    let after:=innerGuard before
    have hpAfter : after.pc=address 6:=by
      simp [after,innerGuard,hc.rightRow,hc.rightRank]
    have hcAfter : Cache initial α (rightRank initial) e after:=hc.transfer (fun _ _=>rfl)
    have hpPrefix : Prefix initial e after:=
      hPrefix.transport rfl (fun _ _ _ _=>rfl) (fun _ _=>rfl)
    exact ⟨1,after,inner_guard_execute before hp,hpAfter,by simp,hcAfter,hpPrefix⟩
  | succ remaining ih =>
    intro β e before hEnd hp hc hPrefix hFlat
    have hβ : β<rightRank initial:=by omega
    obtain ⟨t1,next,he1,hp1,ht1,hc1,hPrefix1⟩:=
      inner_step initial before α β e hp hb ha hc hPrefix hα hβ hFlat
    obtain ⟨t2,after,he2,hp2,ht2,hc2,hPrefix2⟩:=
      ih (β+1) (e+1) next (by omega) hp1 hc1 hPrefix1 (by omega)
    have heAll : execute matrixProgram (t1+t2) before=some after:=by
      rw [execute_add,he1,Option.bind_some,he2]
    have hClock : t1+t2 ≤ (remaining+1)*
        (NLALocalIterationCauchyEntryProgram.clock (order initial) (queries initial)+8)+1:=by
      rw [Nat.add_mul]
      omega
    refine ⟨t1+t2,after,heAll,hp2,hClock,?_,?_⟩
    · simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hc2
    · simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hPrefix2

end NLALocalIterationCauchyMatrixInner
end

