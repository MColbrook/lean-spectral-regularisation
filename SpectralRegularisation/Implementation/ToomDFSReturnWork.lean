module

/- Shared return-handler control and parent-state recovery. -/
public import SpectralRegularisation.Implementation.ToomDFSDescendWork
public import SpectralRegularisation.Implementation.LocalMetadataLogCostWork

@[expose] public section

noncomputable section
namespace NLAToomDFSReturn
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAToomDFSController NLAToomDFSCall

theorem return_guard_fetch (k : ℕ) (s : MachineState) (hpc : s.pc = address k 14) :
    (controller k)[s.pc]? = some (.indexBranchLT 1002 116 (address k 27) (address k 15)) := by
  rw [hpc,controller_split k 14 (by decide),←beforeBlocks_length k 14 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks k 14) (afterBlocks k 14)
      (.indexBranchLT 1002 116 (address k 27) (address k 15))

theorem root_exit (k : ℕ) (s : MachineState) (hpc : s.pc = address k 14)
    (hDepth : s.indices 1002 = 0) (hOne : s.indices 116 = 1) :
    execute (controller k) 1 s = some {s with pc := address k 27} ∧
      Halted (controller k) {s with pc := address k 27} := by
  have hFetch := return_guard_fetch k s hpc
  constructor
  · simp [execute,step,hFetch,hDepth,hOne]
  · change (controller k)[address k 27]? = some .halt
    rw [controller_split k 27 (by decide),←beforeBlocks_length k 27 (by decide)]
    simpa only [block,List.append_assoc,List.singleton_append] using
      instruction_at_prefix (beforeBlocks k 27) (afterBlocks k 27) .halt

theorem return_values (s : MachineState) :
    (run returnAssignments s).indices 1003 = s.indices 1001+4*s.indices 64 ∧
    (run returnAssignments s).indices 5 = s.indices 1000 := by
  simp [run,returnAssignments,applyAssignment,destination,value,Nat.mul_comm]

theorem restore_values (s : MachineState) :
    (run restoreAssignments s).indices 1000 = s.indices 5 ∧
    (run restoreAssignments s).indices 1001 = s.indices 1001-32*s.indices 64 ∧
    (run restoreAssignments s).indices 1002 = s.indices 1002-s.indices 116 := by
  simp [run,restoreAssignments,applyAssignment,destination,value,Nat.mul_comm]

/-- Only local dimensions/rank are decoded; arena addresses are never serialized. -/
theorem decodeWork_local (n rank d : ℕ) :
    NLANaturalStackFrames.decodeWork [n,rank,d] ≤ n+rank+d := by
  have hn := NLAUniformMatrixSchedulerTerms.clog_two_succ_le n
  have hr := NLAUniformMatrixSchedulerTerms.clog_two_succ_le rank
  have hd := NLAUniformMatrixSchedulerTerms.clog_two_succ_le d
  simp only [NLANaturalStackFrames.decodeWork] at *
  omega

theorem return_clock_local (k n rank d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (hn : n = k*d) (hr : rank < nodeCount k) :
    11*NLANaturalStackFrames.decodeWork [n,rank,d]+60 ≤ 104*n := by
  have hN : 1 ≤ n := by rw [hn]; nlinarith
  have hD : d ≤ n := by rw [hn]; nlinarith
  have hK : k ≤ n := by rw [hn]; nlinarith
  have hRank : rank ≤ 2*n := by unfold nodeCount at hr; omega
  have hWork := decodeWork_local n rank d
  omega

set_option maxHeartbeats 800000 in
theorem return_execution (k n rank d base stack depth : ℕ) (s : MachineState)
    (hpc : s.pc = address k 14) (hD : s.indices 64 = d)
    (hBase : s.indices 1001 = base+32*n) (hStack : s.indices 1000 = stack+3)
    (hDepth : s.indices 1002 = depth+1) (hOne : s.indices 116 = 1)
    (h0 : s.memory stack = (n : ℝ)) (h1 : s.memory (stack+1) = (rank : ℝ))
    (h2 : s.memory (stack+2) = (d : ℝ)) :
    ∃ steps final, execute (controller k) steps s = some final ∧ final.pc = address k 19 ∧
      final.indices 64 = n ∧ final.indices 65 = rank ∧ final.indices 66 = d ∧
      final.indices 1000 = stack ∧ final.indices 1001 = base ∧ final.indices 1002 = depth ∧
      final.indices 1003 = base+32*n+4*d ∧ final.memory = s.memory ∧
      (∀ r, 1024 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 4 ≤ r → final.registers r = s.registers r) ∧
      steps ≤ 11*NLANaturalStackFrames.decodeWork [n,rank,d]+60 := by
  let entered : MachineState := {s with pc := address k 15}
  have hGuard : execute (controller k) 1 s = some entered := by
    have hFetch := return_guard_fetch k s hpc
    simp [execute,step,hFetch,hDepth,hOne,entered]
  let sourceC : MachineState := {entered with pc := 0}
  let capturedData := run returnAssignments sourceC
  obtain ⟨heC,hhC,hpC⟩ := program_correct returnAssignments sourceC rfl
  let captured := callResult k 15 16 capturedData
  have heCapture : execute (controller k) 6 entered = some captured :=
    execute_call k 15 16 (program returnAssignments) (by decide) rfl entered capturedData rfl 5 heC hhC
  obtain ⟨hOutC,hPtrC⟩ := return_values sourceC
  have hCapturedOutput : captured.indices 1003 = base+32*n+4*d := by
    change capturedData.indices 1003 = _
    change capturedData.indices 1003 = sourceC.indices 1001+4*sourceC.indices 64 at hOutC
    rw [hOutC]
    change s.indices 1001+4*s.indices 64 = _
    rw [hBase,hD]
  have hTop : captured.indices 5 = stack+3 := hPtrC.trans hStack
  have captureIndex (r : ℕ) (hr : 76 ≤ r) (hOut : r ≠ 1003) : captured.indices r = s.indices r := by
    change (run returnAssignments sourceC).indices r = sourceC.indices r
    apply run_index_outside
    simp [returnAssignments,destination]
    omega
  have hmC : captured.memory = s.memory := run_memory _ _
  have hrC : captured.registers = s.registers := run_reals _ _
  let sourceP : MachineState := {captured with pc := 0}
  have hWords : ∀ i < 3, sourceP.memory (stack+i) = ([n,rank,d].getD i 0 : ℝ) := by
    intro i hi
    interval_cases i
    · change captured.memory stack = (n : ℝ)
      exact (congrFun hmC stack).trans h0
    · change captured.memory (stack+1) = (rank : ℝ)
      exact (congrFun hmC (stack+1)).trans h1
    · change captured.memory (stack+2) = (d : ℝ)
      exact (congrFun hmC (stack+2)).trans h2
  obtain ⟨tp,poppedData,heP,hhP,htP,hpP,hPtrP,hmP,hValP,hiP,hrP⟩ :=
    NLANaturalStackFrames.popProgram_correct 3 stack [n,rank,d] sourceP rfl rfl hTop hWords
  let popped := callResult k 16 17 poppedData
  have hePop : execute (controller k) (tp+1) captured = some popped :=
    execute_call k 16 17 (NLANaturalStackFrames.popProgram 3) (by decide) rfl captured poppedData rfl tp heP hhP
  have popIndex (r : ℕ) (hr : 76 ≤ r) (hOut : r ≠ 1003) : popped.indices r = s.indices r :=
    (hiP r (by omega)).trans (captureIndex r hr hOut)
  let sourceM : MachineState := {popped with pc := 0}
  obtain ⟨marshaledData,heM,hhM,hpM,hValM,hiM,hmM,hrM⟩ :=
    NLANaturalFrameMarshalling.metadataCopyProgram_correct 3 8 64 sourceM
      (by decide) (by decide) (Or.inr (by decide)) rfl
  let marshaled := callResult k 17 18 marshaledData
  have heMarshal : execute (controller k) 5 popped = some marshaled :=
    execute_call k 17 18 (NLANaturalFrameMarshalling.metadataCopyProgram 3 8 64)
      (by decide) rfl popped marshaledData rfl 4 heM hhM
  have hRecovered (i : ℕ) (hi : i < 3) : marshaled.indices (64+i) = [n,rank,d].getD i 0 :=
    (hValM i hi).trans (hValP i hi)
  have hParentN : marshaled.indices 64 = n := by simpa using hRecovered 0 (by decide)
  have hParentRank : marshaled.indices 65 = rank := by simpa using hRecovered 1 (by decide)
  have hParentD : marshaled.indices 66 = d := by simpa using hRecovered 2 (by decide)
  have marshalHigh (r : ℕ) (hr : 76 ≤ r) : marshaled.indices r = popped.indices r :=
    hiM r (Or.inr (by omega)) (by omega)
  have hPtrM : marshaled.indices 5 = stack := (hiM 5 (Or.inl (by decide)) (by decide)).trans hPtrP
  have hBaseM : marshaled.indices 1001 = base+32*n :=
    (marshalHigh 1001 (by decide)).trans ((popIndex 1001 (by decide) (by decide)).trans hBase)
  have hDepthM : marshaled.indices 1002 = depth+1 :=
    (marshalHigh 1002 (by decide)).trans ((popIndex 1002 (by decide) (by decide)).trans hDepth)
  have hOneM : marshaled.indices 116 = 1 :=
    (marshalHigh 116 (by decide)).trans ((popIndex 116 (by decide) (by decide)).trans hOne)
  have hOutM : marshaled.indices 1003 = base+32*n+4*d :=
    (marshalHigh 1003 (by decide)).trans ((hiP 1003 (by decide)).trans hCapturedOutput)
  let sourceR : MachineState := {marshaled with pc := 0}
  let restoredData := run restoreAssignments sourceR
  obtain ⟨heR,hhR,hpR⟩ := program_correct restoreAssignments sourceR rfl
  let final := callResult k 18 19 restoredData
  have heRestore : execute (controller k) 7 marshaled = some final :=
    execute_call k 18 19 (program restoreAssignments) (by decide) rfl marshaled restoredData rfl 6 heR hhR
  have hTrace : execute (controller k) (1+6+(tp+1)+5+7) s = some final := by
    rw [execute_add,execute_add,execute_add,execute_add,hGuard,Option.bind_some,heCapture,
      Option.bind_some,hePop,Option.bind_some,heMarshal,Option.bind_some,heRestore]
  obtain ⟨hCursorR,hBaseR,hDepthR⟩ := restore_values sourceR
  have restoreIndex (r : ℕ) (hOut : r ∉ [7,1000,60,61,1001,1002]) : final.indices r = marshaled.indices r := by
    change (run restoreAssignments sourceR).indices r = sourceR.indices r
    apply run_index_outside
    simpa [restoreAssignments,destination] using hOut
  refine ⟨1+6+(tp+1)+5+7,final,hTrace,rfl,
    (restoreIndex 64 (by decide)).trans hParentN,(restoreIndex 65 (by decide)).trans hParentRank,
    (restoreIndex 66 (by decide)).trans hParentD,?_,?_,?_,
    (restoreIndex 1003 (by decide)).trans hOutM,?_,?_,?_,by omega⟩
  · exact hCursorR.trans hPtrM
  · change restoredData.indices 1001 = base
    rw [hBaseR]
    change marshaled.indices 1001-32*marshaled.indices 64 = _
    rw [hBaseM,hParentN,Nat.add_sub_cancel]
  · change restoredData.indices 1002 = depth
    rw [hDepthR]
    change marshaled.indices 1002-marshaled.indices 116 = _
    rw [hDepthM,hOneM,Nat.add_sub_cancel]
  · dsimp only [final,callResult,jumpState,relocateState]
    rw [run_memory]
    dsimp only [sourceR,marshaled,callResult,jumpState,relocateState]
    rw [hmM]
    dsimp only [sourceM,popped,callResult,jumpState,relocateState]
    rw [hmP]
    exact hmC
  · intro r hr
    exact (restoreIndex r (by simp;omega)).trans ((marshalHigh r (by omega)).trans (popIndex r (by omega) (by omega)))
  · intro r hr
    dsimp only [final,callResult,jumpState,relocateState]
    rw [run_reals]
    dsimp only [sourceR,marshaled,callResult,jumpState,relocateState]
    rw [hrM]
    dsimp only [sourceM,popped,callResult,jumpState,relocateState]
    exact (hrP r hr).trans (congrFun hrC r)

end NLAToomDFSReturn
