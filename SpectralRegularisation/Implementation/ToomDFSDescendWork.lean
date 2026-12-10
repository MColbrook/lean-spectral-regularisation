module

/- Actual fixed-frame serialization and the shared recursive-entry jump. -/
public import SpectralRegularisation.Implementation.ToomDFSChildCopyWork

@[expose] public section

noncomputable section
namespace NLAToomDFSDescend
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAToomDFSController NLAToomDFSCall

theorem activate_values (s : MachineState) :
    (run activateAssignments s).indices 1000 = s.indices 5 ∧
    (run activateAssignments s).indices 1001 = s.indices 75 ∧
    (run activateAssignments s).indices 64 = s.indices 66 ∧
    (run activateAssignments s).indices 1002 = s.indices 1002+s.indices 116 := by
  simp [run,activateAssignments,applyAssignment,destination,value]

/-- Exactly25 actual instructions marshal (n,rank,d), push three exact real
    words, advance cursor/depth and jump to the one shared entry label. -/
theorem descend_execution (k n rank d stack childBase depth : ℕ) (s : MachineState)
    (hpc : s.pc = address k 10) (hN : s.indices 64 = n) (hRank : s.indices 65 = rank)
    (hD : s.indices 66 = d) (hStack : s.indices 1000 = stack) (hChild : s.indices 75 = childBase)
    (hDepth : s.indices 1002 = depth) (hOne : s.indices 116 = 1) :
    ∃ final, execute (controller k) 25 s = some final ∧ final.pc = 0 ∧
      final.indices 64 = d ∧ final.indices 1000 = stack+3 ∧
      final.indices 1001 = childBase ∧ final.indices 1002 = depth+1 ∧
      final.memory stack = (n : ℝ) ∧ final.memory (stack+1) = (rank : ℝ) ∧
      final.memory (stack+2) = (d : ℝ) ∧
      (∀ a, a < stack ∨ stack+3 ≤ a → final.memory a = s.memory a) ∧
      (∀ r, 1024 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 1 ≤ r → final.registers r = s.registers r) := by
  let sourceM : MachineState := {s with pc := 0}
  obtain ⟨mResult,heM,hhM,hpM,hvM,hiM,hmM,hrM⟩ :=
    NLANaturalFrameMarshalling.metadataCopyProgram_correct 3 64 8 sourceM
      (by decide) (by decide) (Or.inl (by decide)) rfl
  let marshaled := callResult k 10 11 mResult
  have heMarshal : execute (controller k) 5 s = some marshaled :=
    execute_call k 10 11 (NLANaturalFrameMarshalling.metadataCopyProgram 3 64 8)
      (by decide) rfl s mResult hpc 4 heM hhM
  have marshalIndex (r : ℕ) (hr : 11 ≤ r) : marshaled.indices r = s.indices r :=
    hiM r (Or.inr hr) (by omega)
  let sourceS : MachineState := {marshaled with pc := 0}
  let pushSetup := run [.literal 7 0,.add 5 1000 7] sourceS
  obtain ⟨heS,hhS,hpS⟩ := program_correct [.literal 7 0,.add 5 1000 7] sourceS rfl
  let pushReady := callResult k 11 12 pushSetup
  have heSetup : execute (controller k) 3 marshaled = some pushReady :=
    execute_call k 11 12 (program [.literal 7 0,.add 5 1000 7]) (by decide) rfl
      marshaled pushSetup rfl 2 heS hhS
  have hPtr : pushReady.indices 5 = stack := by
    change pushSetup.indices 5 = stack
    have hGlobal : sourceS.indices 1000 = stack := (marshalIndex 1000 (by decide)).trans hStack
    simp [pushSetup,run,applyAssignment,destination,value,hGlobal]
  have setupIndex (r : ℕ) (hr : 8 ≤ r) : pushReady.indices r = marshaled.indices r := by
    exact run_index_outside [.literal 7 0,.add 5 1000 7] sourceS r (by simp [destination];omega)
  let sourceP : MachineState := {pushReady with pc := 0}
  obtain ⟨pResult,heP,hhP,hpP,hPtrP,hwP,hfP,hiP,hrP⟩ :=
    NLANaturalStackFrames.pushProgram_correct 3 stack sourceP rfl hPtr
  let pushed := callResult k 12 13 pResult
  have hePush : execute (controller k) 11 pushReady = some pushed :=
    execute_call k 12 13 (NLANaturalStackFrames.pushProgram 3) (by decide) rfl
      pushReady pResult rfl 10 heP hhP
  have pushIndex (r : ℕ) (hr : 11 ≤ r) : pushed.indices r = s.indices r :=
    (hiP r (by omega) (by omega)).trans ((setupIndex r (by omega)).trans (marshalIndex r hr))
  let sourceA : MachineState := {pushed with pc := 0}
  let activated := run activateAssignments sourceA
  obtain ⟨heA,hhA,hpA⟩ := program_correct activateAssignments sourceA rfl
  let final := callResult k 13 0 activated
  have heActivate : execute (controller k) 6 pushed = some final :=
    execute_call k 13 0 (program activateAssignments) (by decide) rfl pushed activated rfl 5 heA hhA
  have hTrace : execute (controller k) 25 s = some final := by
    rw [show 25 = 5+3+11+6 by decide,execute_add,execute_add,execute_add,
      heMarshal,Option.bind_some,heSetup,Option.bind_some,hePush,Option.bind_some,heActivate]
  obtain ⟨hCursor,hBase,hDim,hDep⟩ := activate_values sourceA
  have hSourceD : sourceA.indices 66 = d := (pushIndex 66 (by decide)).trans hD
  have hSourceBase : sourceA.indices 75 = childBase := (pushIndex 75 (by decide)).trans hChild
  have hSourceDepth : sourceA.indices 1002 = depth := (pushIndex 1002 (by decide)).trans hDepth
  have hSourceOne : sourceA.indices 116 = 1 := (pushIndex 116 (by decide)).trans hOne
  have hmS : pushReady.memory = marshaled.memory := run_memory _ _
  have hmA : final.memory = pushed.memory := run_memory _ _
  have hrS : pushReady.registers = marshaled.registers := run_reals _ _
  have hrA : final.registers = pushed.registers := run_reals _ _
  have hSaved (i : ℕ) (hi : i < 3) : final.memory (stack+i) = (s.indices (64+i) : ℝ) := by
    rw [congrFun hmA]
    change pResult.memory (stack+i) = _
    rw [hwP i hi]
    change (pushReady.indices (8+i) : ℝ) = _
    exact congrArg (fun q : ℕ => (q : ℝ)) ((setupIndex (8+i) (by omega)).trans (hvM i hi))
  refine ⟨final,hTrace,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change activated.indices 64 = d
    rw [hDim,hSourceD]
  · change activated.indices 1000 = stack+3
    rw [hCursor]
    exact hPtrP
  · change activated.indices 1001 = childBase
    rw [hBase,hSourceBase]
  · change activated.indices 1002 = depth+1
    rw [hDep,hSourceDepth,hSourceOne]
  · simpa only [Nat.add_zero,hN] using hSaved 0 (by decide)
  · simpa only [hRank] using hSaved 1 (by decide)
  · simpa only [hD] using hSaved 2 (by decide)
  · intro a ha
    exact (congrFun hmA a).trans ((hfP a ha).trans ((congrFun hmS a).trans (congrFun hmM a)))
  · intro r hr
    have hKeep : activated.indices r = sourceA.indices r := by
      apply run_index_outside
      have hWrite : ∀ a ∈ activateAssignments, destination a < 1024 := by simp [activateAssignments,destination]
      intro a ha
      have h := hWrite a ha
      omega
    exact hKeep.trans (pushIndex r (by omega))
  · intro r hr
    exact (congrFun hrA r).trans ((hrP r (by omega)).trans ((congrFun hrS r).trans (congrFun hrM r)))

end NLAToomDFSDescend
