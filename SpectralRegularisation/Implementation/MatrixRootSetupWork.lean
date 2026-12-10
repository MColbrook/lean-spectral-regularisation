module

public import SpectralRegularisation.Implementation.MatrixRecursiveExecutionWork

@[expose] public section

noncomputable section
namespace NLAMatrixRootSetup

open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLAUniformMatrixSchedulerTerms NLAUniformMatrixRecursiveExecution

/-! Ordinary-index allocation and control initialization for the fixed root
wrapper. Raw dimensions/addresses are ordinary indices1004..1007. -/

def rawEnd (n a b output : ℕ) : ℕ :=
  max (max (a+2*n*n) (b+2*n*n)) (output+2*n*n)

def endSetupProgram : Program := [
  .indexLiteral 1059 0 1,
  .indexMul 1055 1004 1004 2,
  .indexAdd 1055 1055 1055 3,
  .indexAdd 1056 1005 1055 4,
  .indexAdd 1057 1006 1055 5,
  .indexAdd 1058 1007 1055 6,
  .halt]

def endsReady (s : MachineState) (n a b output : ℕ) : MachineState :=
  {s with pc := 6, indices :=
    Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 1059 0) 1055 (2*n*n)) 1056 (a+2*n*n)) 1057 (b+2*n*n)) 1058 (output+2*n*n)}

theorem endSetup_execute (s : MachineState) (n a b output : ℕ) (hpc : s.pc = 0)
    (hN : s.indices 1004 = n) (hA : s.indices 1005 = a) (hB : s.indices 1006 = b)
    (hOutput : s.indices 1007 = output) :
    execute endSetupProgram 6 s = some (endsReady s n a b output) := by
  have hSquare : n*n+n*n = 2*n*n := by ring
  simp [execute,step,endSetupProgram,endsReady,hpc,hN,hA,hB,hOutput,hSquare]

def maximumProgram (source : ℕ) : Program := [
  .indexBranchLT 1056 source 1 2,
  .indexAdd 1056 source 1059 2,
  .halt]

def maximumReady (s : MachineState) (source : ℕ) : MachineState :=
  {s with pc := 2, indices := Function.update s.indices 1056 (max (s.indices 1056) (s.indices source))}

theorem maximumProgram_correct (source : ℕ) (s : MachineState) (hpc : s.pc = 0)
    (hZero : s.indices 1059 = 0) :
    ∃ ticks, execute (maximumProgram source) ticks s = some (maximumReady s source) ∧
      ticks ≤ 2 ∧ Halted (maximumProgram source) (maximumReady s source) := by
  by_cases hLess : s.indices 1056 < s.indices source
  · refine ⟨2,?_,by decide,?_⟩
    · simp [execute,step,maximumProgram,maximumReady,hpc,hZero,hLess,max_eq_right hLess.le]
    · simp [Halted,maximumProgram,maximumReady]
  · refine ⟨1,?_,by decide,?_⟩
    · have hLe : s.indices source ≤ s.indices 1056 := by omega
      simp [execute,step,maximumProgram,maximumReady,hpc,hLess,max_eq_left hLe]
    · simp [Halted,maximumProgram,maximumReady]

def controlSetupProgram (q R : ℕ) : Program := [
  .indexAdd 1023 1056 1059 1,
  .indexLiteral 1060 (3*(R*q*q)) 2,
  .indexAdd 1001 1023 1060 3,
  .indexMul 1061 64 64 4,
  .indexLiteral 1062 16 5,
  .indexMul 1061 1061 1062 6,
  .indexAdd 1000 1001 1061 7,
  .indexAdd 1002 1000 1059 8,
  .indexLiteral 1008 R 9,
  .indexLiteral 1009 1 10,
  .indexLiteral 1011 0 11,
  .indexLiteral 1012 2 12,
  .indexLiteral 1013 4 13,
  .halt]

def controlReady (s : MachineState) (q R N table : ℕ) : MachineState :=
  let arena := table+3*(R*q*q)
  let stack := arena+16*N*N
  let ix := Function.update s.indices 1023 table
  let ix := Function.update ix 1060 (3*(R*q*q))
  let ix := Function.update ix 1001 arena
  let ix := Function.update ix 1061 (N*N)
  let ix := Function.update ix 1062 16
  let ix := Function.update ix 1061 (16*N*N)
  let ix := Function.update ix 1000 stack
  let ix := Function.update ix 1002 stack
  let ix := Function.update ix 1008 R
  let ix := Function.update ix 1009 1
  let ix := Function.update ix 1011 0
  let ix := Function.update ix 1012 2
  {s with pc := 13, indices := Function.update ix 1013 4}

theorem controlSetup_execute (q R N table : ℕ) (s : MachineState) (hpc : s.pc = 0)
    (hN : s.indices 64 = N) (hTable : s.indices 1056 = table) (hZero : s.indices 1059 = 0) :
    execute (controlSetupProgram q R) 13 s = some (controlReady s q R N table) := by
  have hSquare : N*N*16 = 16*N*N := by ring
  simp [execute,step,controlSetupProgram,controlReady,hpc,hN,hTable,hZero,hSquare]

theorem controlReady_inputs (q R N table : ℕ) (s : MachineState) (hN : s.indices 64 = N) :
    NodeInputs R N (table+3*(R*q*q)) table (table+3*(R*q*q)+16*N*N) (controlReady s q R N table) := by
  constructor <;> simp [controlReady,hN]



theorem endsReady_high (s : MachineState) (n a b output i : ℕ) (hi : 1063 ≤ i) :
    (endsReady s n a b output).indices i = s.indices i := by
  simp only [endsReady,Function.update_apply]
  split_ifs <;> omega

theorem maximumReady_high (s : MachineState) (source i : ℕ) (hi : 1063 ≤ i) :
    (maximumReady s source).indices i = s.indices i := by
  simp only [maximumReady,Function.update_apply]
  split_ifs <;> omega

theorem controlReady_high (s : MachineState) (q R N table i : ℕ) (hi : 1063 ≤ i) :
    (controlReady s q R N table).indices i = s.indices i := by
  have h1023 : i ≠ 1023 := by omega
  have h1060 : i ≠ 1060 := by omega
  have h1001 : i ≠ 1001 := by omega
  have h1061 : i ≠ 1061 := by omega
  have h1062 : i ≠ 1062 := by omega
  have h1000 : i ≠ 1000 := by omega
  have h1002 : i ≠ 1002 := by omega
  have h1008 : i ≠ 1008 := by omega
  have h1009 : i ≠ 1009 := by omega
  have h1011 : i ≠ 1011 := by omega
  have h1012 : i ≠ 1012 := by omega
  have h1013 : i ≠ 1013 := by omega
  simp [controlReady,h1023,h1060,h1001,h1061,h1062,h1000,h1002,h1008,h1009,h1011,h1012,h1013]

def setupSources (q R : ℕ) : List Program :=
  [endSetupProgram, maximumProgram 1057, maximumProgram 1058, controlSetupProgram q R]

theorem setupSources_size (q R : ℕ) : programSize (setupSources q R) = 27 := rfl

theorem rawEnd_covers (n a b output : ℕ) :
    a+2*n*n ≤ rawEnd n a b output ∧ b+2*n*n ≤ rawEnd n a b output ∧
      output+2*n*n ≤ rawEnd n a b output := by
  unfold rawEnd
  exact ⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩

/-- Actual raw-end maximization and control initialization. The table/arena/
stack addresses are computed in Nat registers; none is serialized as a real. -/
theorem setupSources_trace (q R n N a b output : ℕ) (s : MachineState)
    (hN : s.indices 1004 = n) (hA : s.indices 1005 = a) (hB : s.indices 1006 = b)
    (hOutput : s.indices 1007 = output) (hPadded : s.indices 64 = N) :
    ∃ ticks final, ChainExecution (setupSources q R) s ticks final ∧ ticks ≤ 27 ∧
      NodeInputs R N (rawEnd n a b output+3*(R*q*q)) (rawEnd n a b output)
        (rawEnd n a b output+3*(R*q*q)+16*N*N) final ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      final.indices 1004 = n ∧ final.indices 1005 = a ∧ final.indices 1006 = b ∧ final.indices 1007 = output ∧
      final.indices 1051 = s.indices 1051 ∧
      (∀ i, 1063 ≤ i → final.indices i = s.indices i) := by
  let ends := endsReady {s with pc := 0} n a b output
  have hEnds := endSetup_execute {s with pc := 0} n a b output rfl hN hA hB hOutput
  change execute endSetupProgram 6 {s with pc := 0} = some ends at hEnds
  have hEndsHalt : Halted endSetupProgram ends := by simp [Halted,ends,endsReady,endSetupProgram]
  obtain ⟨abTicks,hAB,hABTicks,hABHalt⟩ := maximumProgram_correct 1057 {ends with pc := 0} rfl
    (by simp [ends,endsReady])
  let ab := maximumReady {ends with pc := 0} 1057
  change execute (maximumProgram 1057) abTicks {ends with pc := 0} = some ab at hAB
  change Halted (maximumProgram 1057) ab at hABHalt
  obtain ⟨allTicks,hAll,hAllTicks,hAllHalt⟩ := maximumProgram_correct 1058 {ab with pc := 0} rfl
    (by simp [ab,maximumReady,ends,endsReady])
  let allEnds := maximumReady {ab with pc := 0} 1058
  change execute (maximumProgram 1058) allTicks {ab with pc := 0} = some allEnds at hAll
  change Halted (maximumProgram 1058) allEnds at hAllHalt
  have hPaddedAll : allEnds.indices 64 = N := by
    simpa [allEnds,ab,maximumReady,ends,endsReady] using hPadded
  have hTableAll : allEnds.indices 1056 = rawEnd n a b output := by
    simp [allEnds,ab,maximumReady,ends,endsReady,rawEnd]
  have hZeroAll : allEnds.indices 1059 = 0 := by
    simp [allEnds,ab,maximumReady,ends,endsReady]
  let final := controlReady {allEnds with pc := 0} q R N (rawEnd n a b output)
  have hControl := controlSetup_execute q R N (rawEnd n a b output) {allEnds with pc := 0}
    rfl hPaddedAll hTableAll hZeroAll
  change execute (controlSetupProgram q R) 13 {allEnds with pc := 0} = some final at hControl
  have hControlHalt : Halted (controlSetupProgram q R) final := by
    simp [Halted,final,controlReady,controlSetupProgram]
  have hTail4 := ChainExecution.cons _ [] allEnds final final 13 0 hControl hControlHalt (ChainExecution.nil final)
  have hTail3 := ChainExecution.cons _ _ ab allEnds final allTicks 14 hAll hAllHalt hTail4
  have hTail2 := ChainExecution.cons _ _ ends ab final abTicks (allTicks+15) hAB hABHalt hTail3
  have hTrace := ChainExecution.cons _ _ s ends final 6 _ hEnds hEndsHalt hTail2
  have hClock : 7+(abTicks+1+(allTicks+15)) = abTicks+allTicks+23 := by omega
  refine ⟨abTicks+allTicks+23,final,?_,by omega,?_,rfl,rfl,?_,?_,?_,?_,?_,?_⟩
  · simpa only [setupSources,hClock] using hTrace
  · exact controlReady_inputs q R N (rawEnd n a b output) {allEnds with pc := 0} hPaddedAll
  · simpa [final,controlReady,allEnds,ab,maximumReady,ends,endsReady] using hN
  · simpa [final,controlReady,allEnds,ab,maximumReady,ends,endsReady] using hA
  · simpa [final,controlReady,allEnds,ab,maximumReady,ends,endsReady] using hB
  · simpa [final,controlReady,allEnds,ab,maximumReady,ends,endsReady] using hOutput
  · simp [final,controlReady,allEnds,ab,maximumReady,ends,endsReady]
  · intro i hi
    exact (controlReady_high {allEnds with pc := 0} q R N (rawEnd n a b output) i hi).trans
      ((maximumReady_high {ab with pc := 0} 1058 i hi).trans
        ((maximumReady_high {ends with pc := 0} 1057 i hi).trans
          (endsReady_high {s with pc := 0} n a b output i hi)))

end NLAMatrixRootSetup

