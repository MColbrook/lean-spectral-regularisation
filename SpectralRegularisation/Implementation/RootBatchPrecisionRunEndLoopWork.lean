module

public import SpectralRegularisation.Implementation.RootBatchPrecisionRunEndWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.PrecisionRunEnd
open DeterministicSpectralRegularisation

/-- Complete fixed run-boundary scan with actual clock and all frames.
The endpoint is either the array end or the first changed key. -/
theorem scan_to_boundary {N source i boundary : ℕ} {key : ℝ} {s : MachineState}
    (h : Config N source key s) (pc : s.pc = 0) (cursor : s.indices 180000 = i)
    (lower : i ≤ boundary) (upper : boundary ≤ N)
    (sameKeys : ∀ q, i ≤ q → q < boundary → s.memory (source+3*q) = key)
    (stops : boundary = N ∨ s.memory (source+3*boundary) ≠ key) :
    ∃ ticks final, execute scan ticks s = some final ∧ Halted scan final ∧ final.pc = 6 ∧
      final.indices 180000 = boundary ∧ Config N source key final ∧ final.memory = s.memory ∧
      (∀ k, k ≠ 180000 → k ≠ 180005 → final.indices k = s.indices k) ∧
      (∀ k, k ≠ 180001 → final.registers k = s.registers k) ∧
      ticks ≤ 6*(boundary-i)+5 := by
  by_cases before : i < boundary
  · have inside : i < N := before.trans_le upper
    have step := equal_step h pc cursor inside (sameKeys i (le_refl _) before)
    have advanced := advance_config h
    have next := advance_cursor h cursor
    have remaining : ∀ q, i+1 ≤ q → q < boundary → (advance s).memory (source+3*q) = key := by
      intro q l r
      exact sameKeys q (by omega) r
    obtain ⟨ticks,final,run,halt,endpc,done,config,memory,indices,reals,clock⟩ :=
      scan_to_boundary (s := advance s) advanced rfl next (by omega) upper remaining stops
    refine ⟨6+ticks,final,?_,halt,endpc,done,config,memory,?_,?_,?_⟩
    · rw [execute_add,step,Option.bind_some]
      exact run
    · intro k notCursor notScratch
      exact (indices k notCursor notScratch).trans (advance_index_frame s k notCursor notScratch)
    · intro k notScratch
      exact (reals k notScratch).trans (advance_real_frame s k notScratch)
    · omega
  · have atBoundary : i = boundary := by omega
    by_cases last : boundary = N
    · obtain ⟨run,halt⟩ := exit_at_end h pc cursor (by omega)
      refine ⟨1,exited s,run,halt,rfl,?_,?_,rfl,?_,?_,by omega⟩
      · simpa only [exited] using cursor.trans atBoundary
      · exact ⟨h.count,h.source,h.one,h.three,h.key⟩
      · intro k _ _; rfl
      · intro k _; rfl
    · have different : s.memory (source+3*i) ≠ key := by
        rw [atBoundary]
        exact stops.resolve_left last
      obtain ⟨run,halt⟩ := exit_changed h pc cursor (by omega) different
      refine ⟨5,peeked s,run,halt,rfl,?_,peeked_config h,rfl,?_,?_,by omega⟩
      · simpa only [peeked,Function.update_of_ne (by decide : (180000:ℕ) ≠ 180005)] using cursor.trans atBoundary
      · intro k _ notScratch
        simp [peeked,Function.update_of_ne notScratch]
      · intro k notScratch
        simp [peeked,Function.update_of_ne notScratch]
termination_by boundary-i

end NLARootBatch.PrecisionRunEnd
end
