module

public import SpectralRegularisation.Implementation.RootBatchPrecisionRunEndLoopWork
public import SpectralRegularisation.Implementation.RootBatchContiguousPrecisionGroupsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.PrecisionGroups
open DeterministicSpectralRegularisation NLARootBatch.OccupiedGroups NLARootBatch.PrecisionRunEnd

/-- The actual read-only run scan returns exactly the cumulative triangular
height of an occupied equal-precision block, charging at most six steps
per member plus five for the boundary. -/
theorem scan_occupied_group {N source : ℕ} (level : Fin N → ℕ) (descending : Antitone level)
    (g : Fin (groupCount level)) (s : MachineState)
    (config : Config N source (-(groupLevel level g : ℝ)) s) (pc : s.pc = 0)
    (cursor : s.indices 180000 = runStart level g)
    (words : ∀ i : Fin N, s.memory (source+3*i.val) = -(level i : ℝ)) :
    ∃ ticks final, execute scan ticks s = some final ∧ Halted scan final ∧ final.pc = 6 ∧
      final.indices 180000 = height level g ∧
      Config N source (-(groupLevel level g : ℝ)) final ∧ final.memory = s.memory ∧
      (∀ k, k ≠ 180000 → k ≠ 180005 → final.indices k = s.indices k) ∧
      (∀ k, k ≠ 180001 → final.registers k = s.registers k) ∧
      ticks ≤ 6*groupSize level g+5 := by
  have split := height_run_start_size level g
  have dimension := height_le_dimension level g
  have sameKeys : ∀ q, runStart level g ≤ q → q < height level g →
      s.memory (source+3*q) = -(groupLevel level g : ℝ) := by
    intro q lower upper
    let i : Fin N := ⟨q, upper.trans_le dimension⟩
    have same := (in_group_iff_interval level descending g i).mpr ⟨lower,upper⟩
    exact (words i).trans (congrArg (fun k : ℕ => -(k : ℝ)) same)
  have stops : height level g = N ∨ s.memory (source+3*height level g) ≠ -(groupLevel level g : ℝ) := by
    by_cases full : height level g = N
    · exact Or.inl full
    · right
      let i : Fin N := ⟨height level g, by omega⟩
      intro equal
      have negs : -(level i : ℝ) = -(groupLevel level g : ℝ) := (words i).symm.trans equal
      have same : level i = groupLevel level g := by exact_mod_cast (neg_inj.mp negs)
      have before := ((in_group_iff_interval level descending g i).mp same).2
      change height level g < height level g at before
      exact (lt_irrefl _) before
  obtain ⟨ticks,final,run,halt,endpc,done,keep,memory,indices,reals,clock⟩ :=
    scan_to_boundary config pc cursor (by omega) dimension sameKeys stops
  refine ⟨ticks,final,run,halt,endpc,done,keep,memory,indices,reals,?_⟩
  have equal : height level g-runStart level g = groupSize level g := by omega
  simpa only [equal] using clock

end NLARootBatch.PrecisionGroups
end
