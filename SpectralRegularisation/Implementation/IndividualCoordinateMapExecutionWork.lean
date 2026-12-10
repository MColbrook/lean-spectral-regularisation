module

public import SpectralRegularisation.Implementation.IndividualCoordinateMapLoopWork

@[expose] public section

/-! Actual complete in-place/disjoint coordinate map from ordinary words.
No value table, supplied successful trace or nonzero-value oracle is used. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualCoordinateMap
open DeterministicSpectralRegularisation NLAComplexSelectionMemory

theorem mapProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hLayout : initial.indices 110202+2*initial.indices 110200 ≤ initial.indices 110201 ∨
      initial.indices 110201+2*initial.indices 110200 ≤ initial.indices 110202 ∨
      initial.indices 110201=initial.indices 110202) :
    ∃ final,execute mapProgram (17*initial.indices 110200+5) initial=some final ∧
      Halted mapProgram final ∧ final.pc=23 ∧
      (∀ j,j< initial.indices 110200 →
        word final.memory (initial.indices 110202) j=mapValue (initial.registers 190) (initial.registers 191)
          (word initial.memory (initial.indices 110201) j)) ∧
      (∀ address,address< initial.indices 110202 ∨ initial.indices 110202+2*initial.indices 110200 ≤ address →
        final.memory address=initial.memory address) ∧
      (∀ i,i≠110210 → i≠110211 → i≠110213 → i≠110214 → final.indices i=initial.indices i) ∧
      (∀ r,6 ≤ r → final.registers r=initial.registers r) := by
  obtain ⟨final,heLoop,hpc,hInv⟩:=map_loop initial (initial.indices 110200) 0 (ready initial)
    (by omega) rfl (ready_invariant initial) hLayout
  have heAll:=NLAScalarTrialSelector.execute_trans mapProgram 4 (17*initial.indices 110200+1)
    initial (ready initial) final (setup_correct initial hp) heLoop
  refine ⟨final,?_,?_,hpc,?_,hInv.memory,hInv.indices,hInv.reals⟩
  · simpa only [show 4+(17*initial.indices 110200+1)=17*initial.indices 110200+5 by omega] using heAll
  · change mapProgram[final.pc]?=some .halt
    rw [hpc]
    rfl
  · intro j hj
    exact hInv.words j hj

end NLAIndividualCoordinateMap
end
