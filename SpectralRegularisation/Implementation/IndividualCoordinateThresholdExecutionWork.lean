module

public import SpectralRegularisation.Implementation.IndividualCoordinateThresholdLoopWork
public import SpectralRegularisation.Implementation.IndividualCoordinateThresholdPostWork

@[expose] public section

/-! Closed actual 28-opcode threshold producer from ordinary matrix words.
The denominator positivity, exact Frobenius value and every frame are
derived internally from the read-only scan and the n>=1 raw domain. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualCoordinateThreshold
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLAIndividualCoordinateAdjustment
open scoped Matrix.Norms.L2Operator

theorem thresholdProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hn : 1 ≤ initial.indices 110000) :
    ∃ final,execute thresholdProgram (20*(initial.indices 110000)^2+18) initial=some final ∧
      Halted thresholdProgram final ∧ final.pc=27 ∧
      final.registers 190=threshold
        (readMatrix initial.memory (initial.indices 110001) (initial.indices 110000))
        (readMatrix initial.memory (initial.indices 110002) (initial.indices 110000)) ∧
      0 < final.registers 190 ∧ final.memory=initial.memory ∧
      (∀ i,i<110100 ∨ 110106 ≤ i → final.indices i=initial.indices i) ∧
      (∀ r,r≠0 → r≠1 → r≠2 → r≠3 → r≠4 → r≠190 →
        final.registers r=initial.registers r) := by
  obtain ⟨scanned,heLoop,hpc,hInv⟩:=scan_loop initial (2*(initial.indices 110000)^2) 0
    (scanReady initial) (by omega) rfl (scan_ready_invariant initial)
  have hN:=hInv.indices 110000 (Or.inl (by decide))
  have hSum : 0 ≤ scanned.registers 0 := by
    rw [hInv.sum]
    exact scanValue_nonneg initial _
  have hePost:=threshold_post scanned hpc (by rw [hN];exact hn) hSum
  have heFirst:=NLAScalarTrialSelector.execute_trans thresholdProgram 8
    (10*(2*(initial.indices 110000)^2)+1) initial (scanReady initial) scanned
    (scan_setup initial hp) heLoop
  have heAll:=NLAScalarTrialSelector.execute_trans thresholdProgram
    (8+(10*(2*(initial.indices 110000)^2)+1)) 9 initial scanned (thresholdPost scanned) heFirst hePost
  have hValue : (thresholdPost scanned).registers 190=threshold
      (readMatrix initial.memory (initial.indices 110001) (initial.indices 110000))
      (readMatrix initial.memory (initial.indices 110002) (initial.indices 110000)) := by
    rw [thresholdPost_value]
    unfold postDenominator threshold
    rw [hN,hInv.sum,scanValue_complete]
    congr 1
    ring
  refine ⟨thresholdPost scanned,?_,rfl,rfl,hValue,?_,hInv.memory,?_,?_⟩
  · simpa only [show 8+(10*(2*(initial.indices 110000)^2)+1)+9=
      20*(initial.indices 110000)^2+18 by omega] using heAll
  · rw [hValue]
    exact threshold_positive hn _ _
  · exact hInv.indices
  · intro r h0 h1 h2 h3 h4 h190
    exact (thresholdPost_real_frame scanned r h0 h1 h2 h3 h4 h190).trans (hInv.reals r h0 h1 h2)

end NLAIndividualCoordinateThreshold
end
