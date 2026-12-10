module

/- Actual non-leaf entry, quotient and arena setup in the complete controller. -/
public import SpectralRegularisation.Implementation.ToomDFSCallWork

@[expose] public section

noncomputable section
namespace NLAToomDFSInternalSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAToomDFSController
open NLAToomDFSCall NLAToomNodeLayout

/-- The non-leaf prefix derives d and all local addresses from n=k*d and base.
    The equality describes the recursion invariant; d is not a machine input. -/
theorem internal_setup_execution (k d base : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (s : MachineState) (hpc : s.pc = 0) (hN : s.indices 64 = k*d)
    (hBase : s.indices 1001 = base) :
    ∃ final, execute (controller k) (3*d+32) s = some final ∧
      final.pc = address k 3 ∧ final.indices 64 = k*d ∧ final.indices 66 = d ∧
      final.indices 65 = 0 ∧ final.indices 62 = base+2*(k*d) ∧
      final.indices 70 = base+4*(k*d) ∧ final.indices 71 = base+8*(k*d) ∧
      final.indices 72 = base+12*(k*d) ∧ final.indices 73 = base+16*(k*d) ∧
      final.indices 74 = base+24*(k*d) ∧ final.indices 75 = base+32*(k*d) ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, 120 ≤ i → final.indices i = s.indices i) := by
  let entered := entryReady k s
  let sourceQ : MachineState := {entered with pc := 0}
  have hEnteredN : entered.indices 64 = k*d := by simpa [entered,entryReady] using hN
  have hEnteredBase : entered.indices 1001 = base := by simpa [entered,entryReady] using hBase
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
  have hDivideN : divided.indices 64 = k*d := by
    exact (hiQ 64 (by decide) (by decide) (by decide) (by decide)).trans hEnteredN
  have hDivideBase : divided.indices 1001 = base := by
    exact (hiQ 1001 (by decide) (by decide) (by decide) (by decide)).trans hEnteredBase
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
  have hFinalN : final.indices 64 = k*d :=
    (layout_frame sourceL 64 (by decide)).trans hDivideN
  have hFinalD : final.indices 66 = d :=
    (layout_frame sourceL 66 (by decide)).trans hD
  obtain ⟨h62,h70,h71,h72,h73,h74,h75,h65⟩ := layout_values sourceL
  have hmL : laidOut.memory = divided.memory := run_memory _ _
  have hvL : laidOut.registers = divided.registers := run_reals _ _
  have hSourceLN : sourceL.indices 64 = k*d := hDivideN
  have hSourceLB : sourceL.indices 1001 = base := hDivideBase
  have hAddress (r c : ℕ) (hr : laidOut.indices r = sourceL.indices 1001+c*sourceL.indices 64) :
      final.indices r = base+c*(k*d) := by
    change laidOut.indices r = _
    rw [hr,hSourceLB,hSourceLN]
  refine ⟨final,hTrace,rfl,hFinalN,hFinalD,h65,?_,?_,?_,?_,?_,?_,?_,
    hmL.trans hmQ,hvL.trans hvQ,?_⟩
  · exact hAddress 62 2 h62
  · exact hAddress 70 4 h70
  · exact hAddress 71 8 h71
  · exact hAddress 72 12 h72
  · exact hAddress 73 16 h73
  · exact hAddress 74 24 h74
  · exact hAddress 75 32 h75
  · intro i hI
    have hLayout : laidOut.indices i = sourceL.indices i :=
      layout_frame sourceL i (by simp; omega)
    have hQuotient : quotient.indices i = sourceQ.indices i := hiQ i (by omega) (by omega) (by omega) (by omega)
    change laidOut.indices i = s.indices i
    rw [hLayout]
    change quotient.indices i = _
    rw [hQuotient]
    simp [sourceQ,entered,entryReady,Function.update_of_ne (by omega : i ≠ 116),
      Function.update_of_ne (by omega : i ≠ 117),Function.update_of_ne (by omega : i ≠ 119)]

end NLAToomDFSInternalSetup
