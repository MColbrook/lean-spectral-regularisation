module

public import SpectralRegularisation.Implementation.UniformThinProductInitializationWork

@[expose] public section

noncomputable section
namespace NLAUniformThinProductControl
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAUniformThinProductProgram NLAUniformThinProductSetup NLAUniformThinProductInitialization

def entryState {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState) : MachineState :=
  {s with
    pc := if 0 < s.indices 1601 then address scheme 2 else address scheme 1
    indices := Function.update s.indices 1617 0}

def resetColumn {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState) : MachineState :=
  {s with pc := address scheme 5,indices := Function.update s.indices 1614 0}

def advanceColumn {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState) : MachineState :=
  {s with pc := address scheme 5,indices := Function.update s.indices 1614 (s.indices 1614+1)}

def advanceRow {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState) : MachineState :=
  {s with pc := address scheme 3,indices := Function.update s.indices 1613 (s.indices 1613+1)}

theorem cache_with_pc {n w a b out : ℕ} {s : MachineState} (h : Caches n w a b out s) (pc : ℕ) :
    Caches n w a b out {s with pc := pc} := cache_transfer h (by intro i hi;rfl)

theorem entry_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState) (hpc : s.pc = 0) :
    execute (thinProductProgram scheme) 2 s = some (entryState scheme s) := by
  rw [program_split scheme 0 (by decide)]
  have hBefore : beforeBlocks scheme 0 = [] := rfl
  rw [hBefore,List.nil_append]
  simp [execute,step,block,hpc,entryState]

theorem row_guard_fetch {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState)
    (hpc : s.pc = address scheme 3) :
    (thinProductProgram scheme)[s.pc]? = some (.indexBranchLT 1613 1611 (address scheme 4) (address scheme 10)) := by
  rw [hpc,program_split scheme 3 (by decide),←beforeBlocks_length scheme 3 (by decide)]
  simpa only [block,show (3:ℕ) ≠ 0 by decide,ite_false,ite_true,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks scheme 3) (afterBlocks scheme 3)
      (.indexBranchLT 1613 1611 (address scheme 4) (address scheme 10))

theorem column_guard_fetch {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState)
    (hpc : s.pc = address scheme 5) :
    (thinProductProgram scheme)[s.pc]? = some (.indexBranchLT 1614 1611 (address scheme 6) (address scheme 9)) := by
  rw [hpc,program_split scheme 5 (by decide),←beforeBlocks_length scheme 5 (by decide)]
  simpa only [block,show (5:ℕ) ≠ 0 by decide,show (5:ℕ) ≠ 3 by decide,ite_false,ite_true,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks scheme 5) (afterBlocks scheme 5)
      (.indexBranchLT 1614 1611 (address scheme 6) (address scheme 9))

theorem row_guard_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState)
    (hpc : s.pc = address scheme 3) :
    execute (thinProductProgram scheme) 1 s = some {s with
      pc := if s.indices 1613 < s.indices 1611 then address scheme 4 else address scheme 10} := by
  simp [execute,step,row_guard_fetch scheme s hpc]

theorem column_guard_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState)
    (hpc : s.pc = address scheme 5) :
    execute (thinProductProgram scheme) 1 s = some {s with
      pc := if s.indices 1614 < s.indices 1611 then address scheme 6 else address scheme 9} := by
  simp [execute,step,column_guard_fetch scheme s hpc]

theorem reset_column_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState)
    (hpc : s.pc = address scheme 4) :
    execute (thinProductProgram scheme) 2 s = some (resetColumn scheme s) := by
  let result := run [.literal 1614 0] {s with pc := 0}
  obtain ⟨he,hh,hp⟩ := program_correct [.literal 1614 0] {s with pc := 0} rfl
  have hTrace : ChainExecution (sources scheme 4) s 2 result :=
    ChainExecution.cons _ [] s result result 1 0 he hh (ChainExecution.nil result)
  have hFull := execute_sources scheme 4 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [sources]) s result hpc hTrace
  simpa [nextBlock,result,run,applyAssignment,value,destination,resetColumn] using hFull

theorem advance_column_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState)
    (hpc : s.pc = address scheme 8) (hOne : s.indices 1612 = 1) :
    execute (thinProductProgram scheme) 2 s = some (advanceColumn scheme s) := by
  let result := run [.add 1614 1614 1612] {s with pc := 0}
  obtain ⟨he,hh,hp⟩ := program_correct [.add 1614 1614 1612] {s with pc := 0} rfl
  have hTrace : ChainExecution (sources scheme 8) s 2 result :=
    ChainExecution.cons _ [] s result result 1 0 he hh (ChainExecution.nil result)
  have hFull := execute_sources scheme 8 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [sources]) s result hpc hTrace
  simpa [nextBlock,result,run,applyAssignment,value,destination,advanceColumn,hOne] using hFull

theorem advance_row_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (s : MachineState)
    (hpc : s.pc = address scheme 9) (hOne : s.indices 1612 = 1) :
    execute (thinProductProgram scheme) 2 s = some (advanceRow scheme s) := by
  let result := run [.add 1613 1613 1612] {s with pc := 0}
  obtain ⟨he,hh,hp⟩ := program_correct [.add 1613 1613 1612] {s with pc := 0} rfl
  have hTrace : ChainExecution (sources scheme 9) s 2 result :=
    ChainExecution.cons _ [] s result result 1 0 he hh (ChainExecution.nil result)
  have hFull := execute_sources scheme 9 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [sources]) s result hpc hTrace
  simpa [nextBlock,result,run,applyAssignment,value,destination,advanceRow,hOne] using hFull

theorem final_halt {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    (thinProductProgram scheme)[address scheme 11]? = some .halt := by
  rw [program_split scheme 11 (by decide),←beforeBlocks_length scheme 11 (by decide)]
  simpa only [block,show (11:ℕ) ≠ 0 by decide,show (11:ℕ) ≠ 3 by decide,show (11:ℕ) ≠ 5 by decide,
    ite_false,ite_true,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks scheme 11) (afterBlocks scheme 11) .halt

end NLAUniformThinProductControl
