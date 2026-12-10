module

/- Actual base case of the concrete shared-call-site controller; not a full
   recursion or fast multiplication theorem. -/
public import SpectralRegularisation.Implementation.ToomDFSControllerWork

@[expose] public section

noncomputable section

namespace NLAToomDFSLeaf

open DeterministicSpectralRegularisation NLANaturalIndexCode NLAToomDFSController

theorem leaf_values (s : MachineState) :
    (run leafAssignments s).indices 16 = s.indices 1001 ∧
    (run leafAssignments s).indices 17 = s.indices 1001+2*s.indices 64 ∧
    (run leafAssignments s).indices 18 = s.indices 1001+4*s.indices 64 := by
  simp [run,leafAssignments,applyAssignment,destination,value,Nat.mul_comm]
  omega

/-- The actual full controller takes its leaf branch and reaches its shared
    return handler in exactly29 instructions, without executing that handler. -/
theorem leaf_execution (k base : ℕ) (s : MachineState) (hpc : s.pc = 0)
    (hN : s.indices 64 = 1) (hBase : s.indices 1001 = base) :
    ∃ final, execute (controller k) 29 s = some final ∧ final.pc = address k 14 ∧
      NLAComplexScalarProduct.complexWord final.memory (base+4) =
        NLAComplexScalarProduct.complexWord s.memory base *
          NLAComplexScalarProduct.complexWord s.memory (base+2) ∧
      (∀ a, a ≠ base+4 → a ≠ base+5 → final.memory a = s.memory a) ∧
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
  refine ⟨final,hTrace,rfl,?_,?_,?_,?_⟩
  · change NLAComplexScalarProduct.complexWord stopped.memory (base+4) = _
    simpa only [hs16,hs17,hs18,hM] using hw
  · intro a ha4 ha5
    exact (hf a (by simpa only [hs18] using ha4) (by simpa only [hs18,Nat.add_assoc] using ha5)).trans (congrFun hM a)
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

end NLAToomDFSLeaf
