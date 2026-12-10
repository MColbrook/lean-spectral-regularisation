module

public import SpectralRegularisation.Implementation.IdentityPaddingRefinementWork
public import SpectralRegularisation.Implementation.UniformMatrixRootWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

noncomputable section
namespace NLAIdentityPaddingProgram
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAUniformMatrixScheduler NLAUniformMatrixRoot NLAUniformMatrixRecursiveExecution
open NLAMatrixLinearForms
open NLAMatrixMemoryRefinement NLAIdentityPaddingRefinement NLAIdentityPaddingDiagonal

/-- Ordinary input metadata1100=n,1101=N,1102=source,1103=destination.
All low controls are initialized rather than required from the caller. -/
def initializeAssignments : List Assignment := [
  .literal 1011 0,.add 64 1101 1011,.add 1001 1103 1011,
  .literal 1000 0,.literal 1008 0,.literal 1009 1,
  .literal 1012 2,.literal 1013 4,.literal 1023 0,.literal 1002 0,
  .add 1004 1100 1011,.add 1005 1102 1011]

def diagonalAssignments : List Assignment := [
  .add 0 64 1011,.add 1 1004 1011,.add 17 1001 1011]

def paddingSources : List Program := [program initializeAssignments]++
  clearAndASources++[program diagonalAssignments,diagonalProgram]

def paddingProgram : Program := chainCode paddingSources 0 (programSize paddingSources)++[.halt]

theorem paddingProgram_length : paddingProgram.length = 75 := by
  simp [paddingProgram,chainCode_length,paddingSources,clearAndASources,programSize,
    programSize_append,program_length,initializeAssignments,diagonalAssignments,
    zeroPadSetup,copyASetup,NLAMemoryZero.zeroProgram_length,
    NLARealWeightedBlockAxpy.blockAxpyProgram_length,diagonalProgram_length]

def initialized (s : MachineState) : MachineState := run initializeAssignments {s with pc := 0}

theorem initialized_values (n N source destination : ℕ) (s : MachineState)
    (hn : s.indices 1100 = n) (hN : s.indices 1101 = N)
    (hSource : s.indices 1102 = source) (hDestination : s.indices 1103 = destination) :
    NodeInputs 0 N destination 0 0 (initialized s) ∧
      (initialized s).indices 1004 = n ∧ (initialized s).indices 1005 = source := by
  have values : (initialized s).indices 64 = N ∧ (initialized s).indices 1001 = destination ∧
      (initialized s).indices 1000 = 0 ∧ (initialized s).indices 1008 = 0 ∧
      (initialized s).indices 1009 = 1 ∧ (initialized s).indices 1011 = 0 ∧
      (initialized s).indices 1012 = 2 ∧ (initialized s).indices 1013 = 4 ∧
      (initialized s).indices 1023 = 0 ∧ (initialized s).indices 1002 = 0 ∧
      (initialized s).indices 1004 = n ∧ (initialized s).indices 1005 = source := by
    simp [initialized,initializeAssignments,run,applyAssignment,value,NLANaturalIndexCode.destination,hn,hN,hSource,hDestination]
  rcases values with ⟨h64,h1001,h1000,h1008,h1009,h1011,h1012,h1013,h1023,h1002,h1004,h1005⟩
  exact ⟨⟨h64,h1001,h1000,h1008,h1009,h1011,h1012,h1013,h1023,by omega⟩,h1004,h1005⟩

theorem initialized_high (s : MachineState) (i : ℕ) (hi : 1024 ≤ i) :
    (initialized s).indices i = s.indices i := by
  apply run_index_outside
  simp [initializeAssignments,destination]
  omega

theorem diagonal_values (n N destination : ℕ) (s : MachineState)
    (hReady : NodeInputs 0 N destination 0 0 s) (hRawN : s.indices 1004 = n) :
    (run diagonalAssignments {s with pc := 0}).indices 0 = N ∧
      (run diagonalAssignments {s with pc := 0}).indices 1 = n ∧
      (run diagonalAssignments {s with pc := 0}).indices 17 = destination := by
  simp [diagonalAssignments,run,applyAssignment,value,NLANaturalIndexCode.destination,hReady.dimension,hReady.activeBase,hReady.zero,hRawN]

theorem padding_trace (n N source destination : ℕ) (hN : n ≤ N) (s : MachineState)
    (hn : s.indices 1100 = n) (hOrder : s.indices 1101 = N)
    (hSource : s.indices 1102 = source) (hDestination : s.indices 1103 = destination)
    (hBefore : source+2*n*n ≤ destination) :
    ∃ ticks final, ChainExecution paddingSources s ticks final ∧ ticks ≤ 100*(N*N+1) ∧
      readMatrix final.memory destination N = paddedIdentity n N hN (readMatrix s.memory source n) ∧
      (∀ a, a < destination ∨ destination+4*N*N ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1024 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨heInit,hhInit,hpInit⟩ := program_correct initializeAssignments {s with pc := 0} rfl
  have hInitCount : initializeAssignments.length = 12 := rfl
  change execute (program initializeAssignments) 12 {s with pc := 0} = some (initialized s) at heInit
  obtain ⟨hReady,hRawN,hRawA⟩ := initialized_values n N source destination s hn hOrder hSource hDestination
  obtain ⟨clearTicks,cleared,heClear,hClearClock,hClearReady,hPadded,hZeroB,hClearFrame,hClearIndex,hClearReal⟩ :=
    clear_and_A_trace 0 n N destination 0 0 source hN (initialized s) hReady hRawN hRawA hBefore
  have hClearedRaw : cleared.indices 1004 = n := (hClearIndex 1004 (by decide)).trans hRawN
  let arguments := run diagonalAssignments {cleared with pc := 0}
  obtain ⟨heArguments,hhArguments,hpArguments⟩ := program_correct diagonalAssignments {cleared with pc := 0} rfl
  change execute (program diagonalAssignments) 3 {cleared with pc := 0} = some arguments at heArguments
  obtain ⟨hArgumentN,hArgumentn,hArgumentBase⟩ := diagonal_values n N destination cleared hClearReady hClearedRaw
  have hArgumentPadded : readMatrix arguments.memory destination N =
      NLAFixedRankMatrixRecursion.zeroPad n N hN (readMatrix s.memory source n) := by
    change readMatrix (run diagonalAssignments {cleared with pc := 0}).memory destination N = _
    rw [run_memory,hPadded]
    change NLAFixedRankMatrixRecursion.zeroPad n N hN (readMatrix (initialized s).memory source n) = _
    rw [show (initialized s).memory = s.memory from run_memory _ _]
  obtain ⟨diagTicks,final,heDiag,hhDiag,hDiagClock,hValue,hDiagFrame,hDiagIndex,hDiagReal⟩ :=
    diagonalProgram_identity n N destination hN (readMatrix s.memory source n) {arguments with pc := 0}
      rfl hArgumentN hArgumentn hArgumentBase hArgumentPadded
  have hTail := ChainExecution.cons diagonalProgram [] arguments final final diagTicks 0
    heDiag hhDiag (ChainExecution.nil final)
  have hArgumentsTail := ChainExecution.cons (program diagonalAssignments) [diagonalProgram]
    cleared arguments final 3 _ heArguments hhArguments hTail
  have hCombined := chainExecution_append heClear hArgumentsTail
  have hTrace := ChainExecution.cons (program initializeAssignments) _ s (initialized s) final
    12 _ heInit hhInit hCombined
  have hClock : 12+1+(clearTicks+(3+1+(diagTicks+1+0))) = clearTicks+diagTicks+18 := by omega
  refine ⟨clearTicks+diagTicks+18,final,?_,?_,hValue,?_,?_,?_⟩
  · simpa only [paddingSources,hClock,List.cons_append,List.nil_append] using hTrace
  · have hSquare := Nat.mul_self_le_mul_self hN
    have hLinear : N ≤ N*N+1 := by nlinarith
    nlinarith only [hClearClock,hDiagClock,hSquare,hLinear,hN,Nat.sub_le N n]
  · intro a ha
    rw [hDiagFrame a (by rcases ha with h|h;exact Or.inl h;right;nlinarith only [h,Nat.zero_le (N*N)])]
    change (run diagonalAssignments {cleared with pc := 0}).memory a = _
    rw [run_memory,hClearFrame a ha]
    exact congrFun (run_memory initializeAssignments {s with pc := 0}) a
  · intro i hi
    have hArgs : arguments.indices i = cleared.indices i := by
      apply run_index_outside
      simp [diagonalAssignments,NLANaturalIndexCode.destination]
      omega
    exact (hDiagIndex i (by omega)).trans (hArgs.trans ((hClearIndex i (by omega)).trans (initialized_high s i hi)))
  · intro i hi
    have hArgs : arguments.registers = cleared.registers := run_reals _ _
    exact (hDiagReal i (by omega)).trans ((congrFun hArgs i).trans
      ((hClearReal i hi).trans (congrFun (run_reals initializeAssignments {s with pc := 0}) i)))

theorem paddingProgram_correct (n N source destination : ℕ) (hN : n ≤ N) (s : MachineState)
    (hpc : s.pc = 0) (hn : s.indices 1100 = n) (hOrder : s.indices 1101 = N)
    (hSource : s.indices 1102 = source) (hDestination : s.indices 1103 = destination)
    (hBefore : source+2*n*n ≤ destination) :
    ∃ ticks final, execute paddingProgram ticks s = some final ∧ Halted paddingProgram final ∧
      final.pc = 74 ∧ ticks ≤ 100*(N*N+1) ∧
      readMatrix final.memory destination N = paddedIdentity n N hN (readMatrix s.memory source n) ∧
      (∀ a, a < destination ∨ destination+4*N*N ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1024 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hw,hm,hi,hr⟩ :=
    padding_trace n N source destination hN s hn hOrder hSource hDestination hBefore
  have hSize : programSize paddingSources = 74 := by
    have hLength : paddingProgram.length = programSize paddingSources+1 := by
      simp [paddingProgram,chainCode_length,programSize]
    rw [paddingProgram_length] at hLength
    omega
  have hNonempty : paddingSources ≠ [] := by simp [paddingSources]
  have hStart : {s with pc := 0} = s := by cases s;simp_all
  have hCompiled := chainExecution_compile hTrace [] [.halt] (programSize paddingSources)
  simp only [List.nil_append,List.length_nil,if_neg hNonempty] at hCompiled
  rw [hStart] at hCompiled
  let final : MachineState := {result with pc := programSize paddingSources}
  refine ⟨ticks,final,hCompiled,?_,hSize,ht,hw,hm,hi,hr⟩
  change paddingProgram[programSize paddingSources]? = some .halt
  rw [paddingProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

theorem paddingProgram_in_caller (before after : Program) (stop : Instruction)
    (n N source destination : ℕ) (hN : n ≤ N) (s : MachineState)
    (hpc : s.pc = before.length) (hn : s.indices 1100 = n) (hOrder : s.indices 1101 = N)
    (hSource : s.indices 1102 = source) (hDestination : s.indices 1103 = destination)
    (hBefore : source+2*n*n ≤ destination) :
    ∃ ticks final, execute (embedProgram before paddingProgram after stop) ticks s = some final ∧
      (embedProgram before paddingProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+74 ∧ ticks ≤ 100*(N*N+1) ∧
      readMatrix final.memory destination N = paddedIdentity n N hN (readMatrix s.memory source n) ∧
      (∀ a, a < destination ∨ destination+4*N*N ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 1024 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let sourceState : MachineState := {s with pc := 0}
  obtain ⟨ticks,result,he,hh,hp,ht,hw,hm,hi,hr⟩ :=
    paddingProgram_correct n N source destination hN sourceState rfl hn hOrder hSource hDestination hBefore
  have hStart : relocateState before.length sourceState = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before paddingProgram after stop ticks sourceState result he
  rw [hStart] at hTrace
  exact ⟨ticks,relocateState before.length result,hTrace,
    embedProgram_halt_target before paddingProgram after stop result hh,
    congrArg (before.length+·) hp,ht,hw,hm,hi,hr⟩

end NLAIdentityPaddingProgram
