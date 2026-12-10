module

public import SpectralRegularisation.Implementation.RootBatchPrecisionGroupLoopCodeWork
public import SpectralRegularisation.Implementation.RootBatchPrecisionDirectoryProgressWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.PrecisionGroups
open DeterministicSpectralRegularisation NLARootBatch.OccupiedGroups

theorem execute_group_cycle (body : Program) (s f : MachineState) (t : ℕ)
    (pc : s.pc = 0) (inside : s.indices 180000 < s.indices 180001)
    (run : execute body t s = some f) (halt : Halted body f) :
    execute (precisionGroupLoop body) (t+2) s = some (afterGroup (relocateState 1 f)) := by
  have entry := group_loop_enter body s pc inside
  obtain ⟨computation,target⟩ := group_loop_body body s f t pc run halt
  have headTrace := NLAScalarTrialSelector.execute_trans _ 1 t _ _ _ entry computation
  have returnStep := group_loop_return body _ target
  have all := NLAScalarTrialSelector.execute_trans _ (1+t) 1 _ _ _ headTrace returnStep
  simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using all

/-- One loop cycle processes exactly the occupied group and increments
the group count, while the independent row cursor reaches its true height. -/
theorem process_group_cycle {N source dest : ℕ} (level : Fin N → ℕ) (descending : Antitone level)
    (g : Fin (groupCount level)) (a : MachineState) (pc : a.pc = 0)
    (count : a.indices 180001 = N) (src : a.indices 180002 = source)
    (one : a.indices 180003 = 1) (three : a.indices 180004 = 3)
    (cursor : a.indices 180000 = runStart level g)
    (group : a.indices 180012 = g.val) (directory : a.indices 180013 = dest)
    (words : ∀ i : Fin N, a.memory (source+3*i.val) = -(level i : ℝ) ∧
      a.memory (source+3*i.val+2) = ((2^(level i) : ℕ) : ℝ)) :
    ∃ ticks f, execute (precisionGroupLoop processPrecisionRun) ticks a = some f ∧ f.pc = 0 ∧
      f.indices 180000 = height level g ∧ f.indices 180012 = g.val+1 ∧ StoredRun level dest g f.memory ∧
      (∀ j, j < dest+5*g.val ∨ dest+5*g.val+5 ≤ j → f.memory j = a.memory j) ∧
      (∀ k, 132700 ≤ k → k ∉ [180000,180005,180010,180011,180014,180007,133005,180012] → f.indices k = a.indices k) ∧
      (∀ k, 132700 ≤ k → k ∉ [180000,180001,180002,180004] → f.registers k = a.registers k) ∧
      f.indices 31 = a.indices 31 ∧ ticks ≤ 6*groupSize level g+61 := by
  have split := height_run_start_size level g
  have used := group_size_positive level g
  have bound := height_le_dimension level g
  have inside : a.indices 180000 < a.indices 180001 := by rw [cursor,count]; omega
  obtain ⟨t,b,run,halt,done,w0,w1,w2,w3,w4,mem,indices,reals,front,clock⟩ :=
    process_precision_run level descending g a pc count src one three cursor group directory words
  have actual := execute_group_cycle processPrecisionRun a b t pc inside run halt
  have oneSaved : b.indices 180003 = 1 := (indices _ (by decide) (by decide)).trans one
  have groupSaved : b.indices 180012 = g.val := (indices _ (by decide) (by decide)).trans group
  refine ⟨t+2,afterGroup (relocateState 1 b),actual,rfl,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · simpa only [afterGroup,relocateState,Function.update_of_ne (by decide : (180000:ℕ) ≠ 180012)] using done
  · simp only [afterGroup,relocateState,Function.update_self,oneSaved,groupSaved]
  · exact ⟨w0,w1,w2,w3,w4⟩
  · exact mem
  · intro k large outside
    have counter : k ≠ 180012 := by
      intro eq; subst k; exact outside (by simp)
    have before : k ∉ [180000,180005,180010,180011,180014,180007,133005] := by
      intro member; exact outside (by simp only [List.mem_cons,List.not_mem_nil,or_false] at *; tauto)
    rw [after_group_index_frame _ k counter]
    exact indices k large before
  · exact reals
  · simpa only [afterGroup,relocateState,Function.update_of_ne (by decide : (31:ℕ) ≠ 180012)] using front

end NLARootBatch.PrecisionGroups
end
