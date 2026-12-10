module

/- Stronger control-field interfaces for three unchanged fixed-controller traces.
   AI-authored refinements of the author's own frozen proofs. No original source
   or theorem is modified; the exact development diff is retained. -/
public import SpectralRegularisation.Implementation.ToomDFSFinishWork
public import SpectralRegularisation.Implementation.ToomDFSLeafWork

@[expose] public section

noncomputable section
namespace NLAToomDFSControlRefinement
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAToomDFSController NLAToomDFSCall
open NLAToomPreparedEvaluation NLAToomStridedGather NLAFixedArityToom
open NLAToomDFSLeaf NLAToomDFSReturn

theorem leaf_execution_framed (k base : ℕ) (s : MachineState) (hpc : s.pc = 0)
    (hN : s.indices 64 = 1) (hBase : s.indices 1001 = base) :
    ∃ final, execute (controller k) 29 s = some final ∧ final.pc = address k 14 ∧
      NLAComplexScalarProduct.complexWord final.memory (base+4) =
        NLAComplexScalarProduct.complexWord s.memory base *
          NLAComplexScalarProduct.complexWord s.memory (base+2) ∧
      (∀ a, a ≠ base+4 → a ≠ base+5 → final.memory a = s.memory a) ∧
      final.indices 116 = 1 ∧ final.indices 119 = nodeCount k ∧
      (∀ i, i ∉ [1,3,7,16,17,18,60,61,116,117,119] → final.indices i = s.indices i) ∧
      (∀ r, 8 ≤ r → final.registers r = s.registers r) := by
  let entered := entryReady k s
  let prepared := run leafAssignments entered
  let scalarStart := jumpState prepared (address k 26)
  have heEntry := entry_execute k s hpc
  have hpEntry : entered.pc = (beforeBlocks k 25).length := by
    simp [entered,entryReady,hN,beforeBlocks_length k 25 (by decide)]
  have hProgram25 := controller_at_call k 25 26 (program leafAssignments) (by decide) rfl
  obtain ⟨heSetup,hFetchSetup⟩ := program_in_caller (beforeBlocks k 25) (afterBlocks k 25)
    (.copy 0 0 (address k 26)) leafAssignments entered hpEntry
  rw [← hProgram25] at heSetup hFetchSetup
  have heSetup7 : execute (controller k) 7 entered = some prepared := heSetup
  have heJump : execute (controller k) 1 prepared = some scalarStart :=
    copy_self_execute _ _ _ hFetchSetup
  have hpScalar : scalarStart.pc = (beforeBlocks k 26).length := by
    simp [scalarStart,jumpState,beforeBlocks_length k 26 (by decide)]
  have hProgram26 := controller_at_call k 26 14 NLAComplexScalarProduct.scalarProductProgram
    (by decide) rfl
  obtain ⟨stopped,heScalar,hFetchScalar,hpStopped,hw,hf,hi,hr⟩ :=
    NLAComplexScalarProduct.scalarProductProgram_in_caller (beforeBlocks k 26) (afterBlocks k 26)
      (.copy 0 0 (address k 14)) scalarStart hpScalar
  rw [← hProgram26] at heScalar hFetchScalar
  let final := jumpState stopped (address k 14)
  have heReturn : execute (controller k) 1 stopped = some final :=
    copy_self_execute _ _ _ hFetchScalar
  have hTrace : execute (controller k) 29 s = some final := by
    rw [show 29 = 4+(7+(1+(16+1))) by decide,execute_add,heEntry,Option.bind_some,
      execute_add,heSetup7,Option.bind_some,execute_add,heJump,Option.bind_some,
      execute_add,heScalar,Option.bind_some,heReturn]
  have hM : scalarStart.memory = s.memory := run_memory leafAssignments entered
  have hV : scalarStart.registers = s.registers := run_reals leafAssignments entered
  obtain ⟨h16,h17,h18⟩ := leaf_values entered
  change prepared.indices 16 = entered.indices 1001 at h16
  change prepared.indices 17 = entered.indices 1001+2*entered.indices 64 at h17
  change prepared.indices 18 = entered.indices 1001+4*entered.indices 64 at h18
  have hEnteredBase : entered.indices 1001 = base := by simpa [entered,entryReady] using hBase
  have hEnteredN : entered.indices 64 = 1 := by simpa [entered,entryReady] using hN
  have hs16 : scalarStart.indices 16 = base := h16.trans hEnteredBase
  have hs17 : scalarStart.indices 17 = base+2 := by
    change prepared.indices 17 = _
    rw [h17,hEnteredBase,hEnteredN]
  have hs18 : scalarStart.indices 18 = base+4 := by
    change prepared.indices 18 = _
    rw [h18,hEnteredBase,hEnteredN]
  refine ⟨final,hTrace,rfl,?_,?_,?_,?_,?_,?_⟩
  · change NLAComplexScalarProduct.complexWord stopped.memory (base+4) = _
    simpa only [hs16,hs17,hs18,hM] using hw
  · intro a ha4 ha5
    exact (hf a (by simpa only [hs18] using ha4) (by simpa only [hs18,Nat.add_assoc] using ha5)).trans (congrFun hM a)
  · change stopped.indices 116 = 1
    rw [hi 116 (by decide) (by decide)]
    change (run leafAssignments entered).indices 116 = _
    rw [run_index_outside leafAssignments entered 116 (by simp [leafAssignments,destination])]
    simp [entered,entryReady]
  · change stopped.indices 119 = nodeCount k
    rw [hi 119 (by decide) (by decide)]
    change (run leafAssignments entered).indices 119 = _
    rw [run_index_outside leafAssignments entered 119 (by simp [leafAssignments,destination])]
    simp [entered,entryReady]
  · intro i hOut
    have hDst : ∀ a ∈ leafAssignments, i ≠ destination a := by
      simp_all [leafAssignments,destination]
    have hIndex := run_index_outside leafAssignments entered i hDst
    have hKeep : stopped.indices i = scalarStart.indices i := hi i (by simp_all) (by simp_all)
    change stopped.indices i = s.indices i
    rw [hKeep]
    change prepared.indices i = _
    rw [hIndex]
    simp_all [entered,entryReady]
  · intro r hR
    exact (hr r hR).trans (congrFun hV r)

theorem evaluation_execution_framed (k d base : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (p q : Polynomial ℂ) (s : MachineState) (hpc : s.pc = 0)
    (hN : s.indices 64 = k*d) (hBase : s.indices 1001 = base)
    (hP : ∀ i < k*d, complexWord s.memory base i = p.coeff i)
    (hQ : ∀ i < k*d, complexWord s.memory (base+2*(k*d)) i = q.coeff i) :
    ∃ steps final, execute (controller k) steps s = some final ∧ final.pc = address k 5 ∧
      final.indices 64 = k*d ∧ final.indices 66 = d ∧ final.indices 65 = 0 ∧
      final.indices 1001 = base ∧
      final.indices 70 = base+4*(k*d) ∧
      final.indices 71 = base+8*(k*d) ∧
      final.indices 72 = base+12*(k*d) ∧
      final.indices 73 = base+16*(k*d) ∧
      final.indices 74 = base+24*(k*d) ∧
      final.indices 75 = base+32*(k*d) ∧
      final.indices 116 = 1 ∧ final.indices 117 = 2 ∧ final.indices 119 = nodeCount k ∧
      (∀ j < 2*k-1, ∀ t < d, complexWord final.memory (base+8*(k*d)+2*d*j) t =
        (blockEvaluation (j : ℂ) (fun a : Fin k => chunk p d a.val)).coeff t) ∧
      (∀ j < 2*k-1, ∀ t < d, complexWord final.memory (base+12*(k*d)+2*d*j) t =
        (blockEvaluation (j : ℂ) (fun a : Fin k => chunk q d a.val)).coeff t) ∧
      (∀ a, a < base+8*(k*d) ∨ base+26*(k*d) ≤ a → final.memory a = s.memory a) ∧
      (∀ r, 120 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 10 ≤ r → final.registers r = s.registers r) ∧
      steps ≤ 3*d+48+2*((2*k-1)*(d*(25*k+26)+13)) := by
  let n := k*d
  let N := 2*k-1
  have hdn : d ≤ n := by dsimp [n]; nlinarith
  have hkn : k ≤ n := by dsimp [n]; nlinarith
  have hnPos : 1 ≤ n := by dsimp [n]; nlinarith
  have hSpan : 2*d*N ≤ 4*n := by
    dsimp [N,n]
    nlinarith [Nat.sub_le (2*k) 1]
  obtain ⟨ready,heReady,hpcReady,hReadyN,hReadyD,hReadyStage,hReadyB,hReadyOut,
      hReadyLeft,hReadyRight,hReadyProducts,hReadyTemp,hReadyChild,hmReady,hvReady,hiReady⟩ :=
    NLAToomDFSInternalSetup.internal_setup_execution k d base hk hd s hpc hN hBase
  have hReadyBase : ready.indices 1001 = base := (hiReady 1001 (by decide)).trans hBase
  obtain ⟨controlReady,heControl,hReadyOne,hReadyTwo,hReadyCount⟩ :=
    NLAToomDFSInternalControl.internal_control_execution k d hk hd s hpc hN
  have hControlEq : controlReady = ready := Option.some.inj (heControl.symm.trans heReady)
  subst controlReady
  let leftSource : MachineState := {ready with pc := 0}
  obtain ⟨tLeft,leftResult,heLeft,hhLeft,hpLeft,hwLeft,hInputLeft,hFrameLeft,hIdxLeft,hRealLeft,hTimeLeft⟩ :=
    preparedEvaluationProgram_correct k d false p base (base+24*n) (base+8*n) leftSource rfl
      hReadyD hReadyBase hReadyTemp hReadyLeft
      (by change ∀ i < k*d, complexWord ready.memory base i = p.coeff i; rw [hmReady]; exact hP)
      (Or.inr (by change base+2*(n+d) ≤ base+24*n; omega))
      (Or.inr (by change base+2*n ≤ base+8*n; omega))
      (Or.inl (by change base+8*n+2*d*N ≤ base+24*n; omega))
  let left := callResult k 3 4 leftResult
  have heLeftCall : execute (controller k) (tLeft+1) ready = some left :=
    execute_call k 3 4 (preparedEvaluationProgram k false) (by decide) rfl
      ready leftResult hpcReady tLeft heLeft hhLeft
  have leftIndex (r : ℕ) (hr : 38 ≤ r) : left.indices r = ready.indices r := hIdxLeft r hr
  have hInputQ : ∀ i < k*d, complexWord left.memory (base+2*n) i = q.coeff i := by
    intro i hi
    have hRe : left.memory (base+2*n+2*i) = s.memory (base+2*n+2*i) :=
      (hFrameLeft _ (Or.inl (by change i < n at hi; omega)) (Or.inl (by change i < n at hi; omega))).trans
        (congrFun hmReady _)
    have hIm : left.memory (base+2*n+2*i+1) = s.memory (base+2*n+2*i+1) :=
      (hFrameLeft _ (Or.inl (by change i < n at hi; omega)) (Or.inl (by change i < n at hi; omega))).trans
        (congrFun hmReady _)
    have hWord : complexWord left.memory (base+2*n) i = complexWord s.memory (base+2*n) i := by
      apply Complex.ext <;> dsimp [complexWord] <;> assumption
    exact hWord.trans (hQ i hi)
  let rightSource : MachineState := {left with pc := 0}
  obtain ⟨tRight,rightResult,heRight,hhRight,hpRight,hwRight,hInputRight,hFrameRight,hIdxRight,hRealRight,hTimeRight⟩ :=
    preparedEvaluationProgram_correct k d true q (base+2*n) (base+24*n) (base+12*n) rightSource rfl
      ((leftIndex 66 (by decide)).trans hReadyD)
      ((leftIndex 62 (by decide)).trans hReadyB)
      ((leftIndex 74 (by decide)).trans hReadyTemp)
      ((leftIndex 72 (by decide)).trans hReadyRight) hInputQ
      (Or.inr (by change base+2*n+2*(n+d) ≤ base+24*n; omega))
      (Or.inr (by change base+2*n+2*n ≤ base+12*n; omega))
      (Or.inl (by change base+12*n+2*d*N ≤ base+24*n; omega))
  let final := callResult k 4 5 rightResult
  have heRightCall : execute (controller k) (tRight+1) left = some final :=
    execute_call k 4 5 (preparedEvaluationProgram k true) (by decide) rfl
      left rightResult rfl tRight heRight hhRight
  have finalIndex (r : ℕ) (hr : 38 ≤ r) : final.indices r = ready.indices r :=
    (hIdxRight r hr).trans (leftIndex r hr)
  have hTrace : execute (controller k) ((3*d+32)+(tLeft+1)+(tRight+1)) s = some final := by
    rw [execute_add,execute_add,heReady,Option.bind_some,heLeftCall,Option.bind_some,heRightCall]
  refine ⟨(3*d+32)+(tLeft+1)+(tRight+1),final,hTrace,rfl,
    (finalIndex 64 (by decide)).trans hReadyN,(finalIndex 66 (by decide)).trans hReadyD,
    (finalIndex 65 (by decide)).trans hReadyStage,(finalIndex 1001 (by decide)).trans hReadyBase,
    (finalIndex 70 (by decide)).trans hReadyOut,
    (finalIndex 71 (by decide)).trans hReadyLeft,
    (finalIndex 72 (by decide)).trans hReadyRight,
    (finalIndex 73 (by decide)).trans hReadyProducts,
    (finalIndex 74 (by decide)).trans hReadyTemp,
    (finalIndex 75 (by decide)).trans hReadyChild,
    (finalIndex 116 (by decide)).trans hReadyOne,(finalIndex 117 (by decide)).trans hReadyTwo,
    (finalIndex 119 (by decide)).trans hReadyCount,
    ?_,hwRight,?_,?_,?_,?_⟩
  · intro j hj t ht
    have hBlock : 2*d*j+2*d ≤ 2*d*N := by
      have h := Nat.mul_le_mul_left (2*d) (show j+1 ≤ N by omega)
      simpa only [Nat.mul_add,Nat.mul_one] using h
    have hRe : final.memory (base+8*n+2*d*j+2*t) = left.memory (base+8*n+2*d*j+2*t) :=
      hFrameRight _ (Or.inl (by omega)) (Or.inl (by omega))
    have hIm : final.memory (base+8*n+2*d*j+2*t+1) = left.memory (base+8*n+2*d*j+2*t+1) :=
      hFrameRight _ (Or.inl (by omega)) (Or.inl (by omega))
    have hWord : complexWord final.memory (base+8*n+2*d*j) t = complexWord left.memory (base+8*n+2*d*j) t := by
      apply Complex.ext <;> dsimp [complexWord] <;> assumption
    exact hWord.trans (hwLeft j hj t ht)
  · intro a ha
    have hT : a < base+24*n ∨ base+24*n+2*k ≤ a := by omega
    have hL : a < base+8*n ∨ base+8*n+2*d*N ≤ a := by omega
    have hR : a < base+12*n ∨ base+12*n+2*d*N ≤ a := by omega
    exact (hFrameRight a hT hR).trans ((hFrameLeft a hT hL).trans (congrFun hmReady a))
  · intro r hr
    exact (finalIndex r (by omega)).trans (hiReady r hr)
  · intro r hr
    exact (hRealRight r hr).trans ((hRealLeft r hr).trans (congrFun hvReady r))
  · omega

set_option maxHeartbeats 800000 in
theorem return_execution_framed (k n rank d base stack depth : ℕ) (s : MachineState)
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
      (∀ r, 76 ≤ r → r ≠ 1000 → r ≠ 1001 → r ≠ 1002 → r ≠ 1003 →
        final.indices r = s.indices r) ∧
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
    (restoreIndex 1003 (by decide)).trans hOutM,?_,?_,?_,?_,by omega⟩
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
  · intro r hr h0 h1 h2 h3
    exact (restoreIndex r (by simp;omega)).trans
      ((marshalHigh r hr).trans (popIndex r hr h3))
  · intro r hr
    dsimp only [final,callResult,jumpState,relocateState]
    rw [run_reals]
    dsimp only [sourceR,marshaled,callResult,jumpState,relocateState]
    rw [hrM]
    dsimp only [sourceM,popped,callResult,jumpState,relocateState]
    exact (hrP r hr).trans (congrFun hrC r)

end NLAToomDFSControlRefinement
