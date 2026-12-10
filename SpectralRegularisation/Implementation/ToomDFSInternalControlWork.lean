module

/- A control-word refinement of the unchanged internal setup trace. -/
public import SpectralRegularisation.Implementation.ToomDFSInternalSetupWork

@[expose] public section

noncomputable section
namespace NLAToomDFSInternalControl
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAToomDFSController
open NLAToomDFSCall NLAToomNodeLayout

theorem internal_control_execution (k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (s : MachineState) (hpc : s.pc = 0) (hN : s.indices 64 = k*d) :
    ∃ final, execute (controller k) (3*d+32) s = some final ∧
      final.indices 116 = 1 ∧ final.indices 117 = 2 ∧ final.indices 119 = nodeCount k := by
  let entered := entryReady k s
  let sourceQ : MachineState := {entered with pc := 0}
  have hEnteredN : entered.indices 64 = k*d := by simpa [entered,entryReady] using hN
  have hpEntry : entered.pc = address k 1 := by
    have hn : ¬k*d < 2 := by nlinarith
    simp [entered,entryReady,hN,hn]
  obtain ⟨quotient,heQ,hhQ,hpQ,hD,hR,hmQ,hvQ,hiQ⟩ :=
    NLAFixedNaturalQuotient.quotientProgram_correct k d 0 (by omega) (by omega) sourceQ rfl
      (by simpa [sourceQ] using hEnteredN)
  let divided := callResult k 1 2 quotient
  have heDivide : execute (controller k) (3*d+6) entered = some divided := by
    simpa using execute_call k 1 2 (NLAFixedNaturalQuotient.quotientProgram k)
      (by decide) rfl entered quotient hpEntry (3*d+5) heQ hhQ
  let sourceL : MachineState := {divided with pc := 0}
  let laidOut := run layoutAssignments sourceL
  obtain ⟨heL,hhL,hpL⟩ := program_correct layoutAssignments sourceL rfl
  let final := callResult k 2 3 laidOut
  have heLayout : execute (controller k) 22 divided = some final := by
    simpa only [layoutAssignments_length] using execute_call k 2 3 (program layoutAssignments)
      (by decide) rfl divided laidOut rfl 21 heL hhL
  have hTrace : execute (controller k) (3*d+32) s = some final := by
    rw [show 3*d+32 = 4+((3*d+6)+22) by omega,execute_add,entry_execute k s hpc,
      Option.bind_some,execute_add,heDivide,Option.bind_some,heLayout]
  have hKeep (r : ℕ) (hr : 76 ≤ r) : final.indices r = entered.indices r := by
    exact (layout_frame sourceL r (by simp;omega)).trans
      (hiQ r (by omega) (by omega) (by omega) (by omega))
  refine ⟨final,hTrace,?_,?_,?_⟩
  · exact (hKeep 116 (by decide)).trans (by simp [entered,entryReady])
  · exact (hKeep 117 (by decide)).trans (by simp [entered,entryReady])
  · exact (hKeep 119 (by decide)).trans (by simp [entered,entryReady])

end NLAToomDFSInternalControl
