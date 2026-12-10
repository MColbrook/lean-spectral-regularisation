module

/- Complete counted finite loop of the actual16-entry gap scan. -/
public import SpectralRegularisation.Implementation.AnnulusGapScanDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusGapScanLoop
open DeterministicSpectralRegularisation NLAAnnulusGapScanMachine NLAAnnulusGapScanData

theorem iterate (g h left right : ℕ) (psi : ℝ) (original : MachineState) :
    ∀ remaining k,k+remaining=h+1 → g≤k → ∀ s : MachineState,s.pc=5 →
      Invariant g h left right psi original k s →
      ∃ ticks final,execute gapProgram ticks s=some final ∧ Halted gapProgram final ∧
        final.pc=15 ∧ Completed g h left right psi original final ∧ ticks≤9*remaining+1 := by
  intro remaining
  induction remaining with
  | zero =>
    intro k hEnd hgk s hpc hInv
    have hK : k=h+1 := by omega
    refine ⟨1,exhaustedState s,exhausted_execute s hpc ?_,gap_halted _ rfl,rfl,
      exhausted_completed g h left right k psi original s hInv hgk hK,by omega⟩
    rw [hInv.limit,hInv.cursor,hK]
  | succ remaining ih =>
    intro k hEnd hgk s hpc hInv
    have hHi : s.indices 4<s.indices 8 := by rw [hInv.cursor,hInv.limit];omega
    by_cases hFail : original.memory (left+k)<original.memory (right+(k-1))*psi
    · have hFailWords : s.memory (s.indices 15+s.indices 4)<
          s.memory (s.indices 16+(s.indices 4-1))*s.registers 5 := by
        simpa only [hInv.memory,hInv.leftBase,hInv.rightBase,hInv.cursor,hInv.factor] using hFail
      have hStep := skip_execute s hpc hHi hInv.one hFailWords
      have hNext := skip_invariant g h left right k psi original s hInv hFail
      obtain ⟨tl,final,hLoop,hHalt,hPc,hDone,hClock⟩ :=
        ih (k+1) (by omega) (by omega) (skipState s) rfl hNext
      refine ⟨9+tl,final,?_,hHalt,hPc,hDone,by omega⟩
      rw [execute_add,hStep,Option.bind_some,hLoop]
    · have hGap : original.memory (right+(k-1))*psi≤original.memory (left+k) := le_of_not_gt hFail
      have hGapWords : s.memory (s.indices 16+(s.indices 4-1))*s.registers 5≤
          s.memory (s.indices 15+s.indices 4) := by
        simpa only [hInv.memory,hInv.leftBase,hInv.rightBase,hInv.cursor,hInv.factor] using hGap
      exact ⟨9,foundState s,found_execute s hpc hHi hInv.one hGapWords,gap_halted _ rfl,rfl,
        found_completed g h left right k psi original s hInv hgk (by omega) hGap,by omega⟩

theorem completed_relocate (g h left right originalOffset resultOffset : ℕ) (psi : ℝ)
    (original result : MachineState) (hDone : Completed g h left right psi original result) :
    Completed g h left right psi (relocateState originalOffset original) (relocateState resultOffset result) := by
  exact ⟨⟨hDone.lower,hDone.upper,hDone.leftBase,hDone.rightBase,hDone.factor⟩,
    hDone.cursorLower,hDone.cursorUpper,hDone.result,hDone.previous,hDone.memory,hDone.indexFrame,hDone.realFrame⟩

end NLAAnnulusGapScanLoop
end
