module

public import SpectralRegularisation.Implementation.RootBatchPrecisionGroupCycleWork
public import SpectralRegularisation.Implementation.RootBatchPrecisionRunAdjacencyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.PrecisionGroups
open DeterministicSpectralRegularisation NLARootBatch.OccupiedGroups
variable {N : ℕ}

def directoryCursor (level : Fin N → ℕ) (j : ℕ) : ℕ :=
  if inside : j < groupCount level then runStart level ⟨j,inside⟩ else N

theorem cursor_after_run (level : Fin N → ℕ) (j : ℕ) (inside : j < groupCount level) :
    height level ⟨j,inside⟩ = directoryCursor level (j+1) := by
  by_cases next : j+1 < groupCount level
  · rw [directoryCursor,dif_pos next]
    exact (next_run_start level j next).symm
  · rw [directoryCursor,dif_neg next]
    have last : j = groupCount level-1 := by omega
    have same : (⟨j,inside⟩ : Fin (groupCount level)) = ⟨groupCount level-1,by omega⟩ := Fin.ext last
    rw [same]
    exact last_run_height level (by omega)

structure DirectoryProgress (level : Fin N → ℕ) (source dest top : ℕ) (initial : ℕ → ℝ)
    (j : ℕ) (s : MachineState) : Prop where
  pc : s.pc = 0
  countWord : s.indices 180001 = N
  sourceWord : s.indices 180002 = source
  oneWord : s.indices 180003 = 1
  threeWord : s.indices 180004 = 3
  groupWord : s.indices 180012 = j
  directoryWord : s.indices 180013 = dest
  cursorWord : s.indices 180000 = directoryCursor level j
  rows : StoredRunPrefix level dest j s.memory
  memory : ∀ a, a < dest ∨ dest+5*j ≤ a → s.memory a = initial a
  frontier : s.indices 31 = top

structure DirectoryComplete (level : Fin N → ℕ) (dest top : ℕ) (initial : ℕ → ℝ)
    (s : MachineState) : Prop where
  count : s.indices 180012 = groupCount level
  cursor : s.indices 180000 = N
  rows : ∀ g, StoredRun level dest g s.memory
  memory : ∀ a, a < dest ∨ dest+5*groupCount level ≤ a → s.memory a = initial a
  frontier : s.indices 31 = top

/-- Every actual loop cycle stores one nonempty precision group. The guard
uses the row cursor, not an externally supplied number of groups. -/
theorem finish_directory {source dest top j : ℕ} (level : Fin N → ℕ) (descending : Antitone level)
    (initial : ℕ → ℝ) (room : source+3*N ≤ dest)
    (words : ∀ i : Fin N, initial (source+3*i.val) = -(level i : ℝ) ∧
      initial (source+3*i.val+2) = ((2^(level i) : ℕ) : ℝ))
    (s : MachineState) (ready : DirectoryProgress level source dest top initial j s)
    (remaining : j ≤ groupCount level) :
    ∃ ticks f, execute (precisionGroupLoop processPrecisionRun) ticks s = some f ∧
      Halted (precisionGroupLoop processPrecisionRun) f ∧ DirectoryComplete level dest top initial f ∧
      ticks ≤ (groupCount level-j)*(6*N+61)+1 := by
  by_cases inside : j < groupCount level
  · let g : Fin (groupCount level) := ⟨j,inside⟩
    have current : s.indices 180000 = runStart level g := by
      simpa only [directoryCursor,dif_pos inside] using ready.cursorWord
    have live (i : Fin N) : s.memory (source+3*i.val) = -(level i : ℝ) ∧
        s.memory (source+3*i.val+2) = ((2^(level i) : ℕ) : ℝ) := by
      have same := source_fields_from_frame source dest j room initial s.memory ready.memory i
      exact ⟨same.1.trans (words i).1,same.2.trans (words i).2⟩
    obtain ⟨u,m,first,mpc,done,counter,row,mem,indices,reals,front,clock⟩ :=
      process_group_cycle level descending g s ready.pc ready.countWord ready.sourceWord
        ready.oneWord ready.threeWord current ready.groupWord ready.directoryWord live
    have next : DirectoryProgress level source dest top initial (j+1) m := by
      refine ⟨mpc,?_,?_,?_,?_,counter,?_,done.trans (cursor_after_run level j inside),?_,?_,front.trans ready.frontier⟩
      · exact (indices _ (by decide) (by decide)).trans ready.countWord
      · exact (indices _ (by decide) (by decide)).trans ready.sourceWord
      · exact (indices _ (by decide) (by decide)).trans ready.oneWord
      · exact (indices _ (by decide) (by decide)).trans ready.threeWord
      · exact (indices _ (by decide) (by decide)).trans ready.directoryWord
      · exact extend_stored_runs level dest j inside s.memory m.memory ready.rows row mem
      · exact extend_directory_frame dest j initial s.memory m.memory ready.memory mem
    obtain ⟨v,f,second,halt,complete,price⟩ := finish_directory level descending initial room words m next (by omega)
    have width : groupSize level g ≤ N := by
      calc
        _ ≤ ∑ h : Fin (groupCount level), groupSize level h :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
        _ = N := total_size level
    have stepPrice : u ≤ 6*N+61 := clock.trans (by omega)
    have splitPrice : (groupCount level-j)*(6*N+61) =
        (groupCount level-(j+1))*(6*N+61)+(6*N+61) := by
      rw [show groupCount level-j = groupCount level-(j+1)+1 by omega,Nat.add_mul,Nat.one_mul]
    exact ⟨u+v,f,NLAScalarTrialSelector.execute_trans _ _ _ _ _ _ first second,halt,complete,by omega⟩
  · have equal : j = groupCount level := by omega
    have cursor : s.indices 180000 = N := by
      rw [ready.cursorWord,equal]
      simp [directoryCursor]
    have count : s.indices 180012 = groupCount level := ready.groupWord.trans equal
    obtain ⟨run,halt⟩ := group_loop_exit processPrecisionRun s ready.pc (by rw [ready.countWord,cursor])
    refine ⟨1,_,run,halt,?_,by omega⟩
    refine ⟨count,cursor,?_,?_,ready.frontier⟩
    · intro g
      exact ready.rows g (by have bound := g.isLt; omega)
    · simpa only [equal] using ready.memory
termination_by groupCount level-j

/-- A conservative quadratic bound still lies within the manuscript's
O(n sum b_i) preprocessing, since every dyadic bit precision is at least one. -/
theorem directory_from_ready {source dest top : ℕ} (level : Fin N → ℕ) (descending : Antitone level)
    (initial : ℕ → ℝ) (room : source+3*N ≤ dest)
    (words : ∀ i : Fin N, initial (source+3*i.val) = -(level i : ℝ) ∧
      initial (source+3*i.val+2) = ((2^(level i) : ℕ) : ℝ))
    (s : MachineState) (ready : DirectoryProgress level source dest top initial 0 s) :
    ∃ ticks f, execute (precisionGroupLoop processPrecisionRun) ticks s = some f ∧
      Halted (precisionGroupLoop processPrecisionRun) f ∧ DirectoryComplete level dest top initial f ∧
      ticks ≤ 100*(N+1)^2 := by
  obtain ⟨ticks,f,run,halt,complete,clock⟩ := finish_directory level descending initial room words s ready (Nat.zero_le _)
  have count := count_le_dimension level
  have price := Nat.mul_le_mul_right (6*N+61) count
  refine ⟨ticks,f,run,halt,complete,?_⟩
  simp only [Nat.sub_zero] at clock
  nlinarith only [clock,price,Nat.zero_le N,Nat.zero_le (N^2)]

end NLARootBatch.PrecisionGroups
end
