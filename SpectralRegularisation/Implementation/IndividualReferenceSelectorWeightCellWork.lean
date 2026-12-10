module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorWeightFrameWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorWeightCacheStepsWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorWeightProgramWork

@[expose] public section

/-! One complete actual weight iteration, using the generated squaring
table and preserving the exact sum/least-maximum prefix. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorWeightCell
open DeterministicSpectralRegularisation NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorWeightProgram NLAIndividualReferenceSelectorWeightData

theorem point_call (initial before : MachineState) (j : ℕ) (hn : 2 ≤ initial.indices 0)
    (hp : before.pc=address 2) (h : Cache initial j before) (hj : j < initial.indices 0) :
    ∃ ticks after,execute weightProgram ticks before=some after ∧
      ticks ≤ 10*depth initial+16 ∧ after.pc=address 3 ∧ Cache initial j after ∧
      after.indices 114202=weight initial j ∧
      after.memory (initial.indices 31+4*initial.indices 0+j)=(weight initial j:ℝ) := by
  have h0:=cache_pc_transfer h 0
  obtain ⟨t,middle,he,hh,ht,hResult⟩:=NLAIndividualReferenceSelectorGreedyRoot.program_correct
    {before with pc:=0} rfl (NLAIndividualReferenceSelectorWeightMeaning.actual_table h0.stable)
  have hAfter:=NLAIndividualReferenceSelectorWeightFrame.point_cache h0 hResult hj
  have hSelected:=NLAIndividualReferenceSelectorWeightMeaning.selected_weight h0 hn hj
  have hGamma : middle.indices 114202=weight initial j:=hResult.gamma.trans hSelected
  have hWord : middle.memory (initial.indices 31+4*initial.indices 0+j)=(weight initial j:ℝ) := by
    have he:=hResult.word
    rw [NLAIndividualReferenceSelectorWeightMeaning.weight_address h0,hSelected] at he
    exact he
  let after:=callResult 3 middle
  refine ⟨t+1,after,?_,?_,rfl,cache_pc_transfer hAfter (address 3),hGamma,hWord⟩
  · exact execute_call 2 3 NLAIndividualReferenceSelectorGreedyCode.greedyProgram
      (by decide) rfl before middle hp t he hh
  · have ht' : t ≤ 10*depth initial+15:=by simpa only [h.stable.depth] using ht
    omega

theorem post_call (initial before : MachineState) (j : ℕ)
    (hp : before.pc=address 3) (h : Cache initial j before)
    (hGamma : before.indices 114202=weight initial j)
    (hWord : before.memory (initial.indices 31+4*initial.indices 0+j)=(weight initial j:ℝ)) :
    ∃ ticks after,execute weightProgram ticks before=some after ∧ ticks ≤ 6 ∧
      after.pc=address 1 ∧ Cache initial (j+1) after := by
  obtain ⟨t,ht,he,hh⟩:=NLAIndividualReferenceSelectorWeightPost.program_correct
    {before with pc:=0} rfl h.one h.zero
  have hAfter:=NLAIndividualReferenceSelectorWeightCacheSteps.post_cache (cache_pc_transfer h 0) hGamma hWord
  let after:=callResult 1 (NLAIndividualReferenceSelectorWeightPost.finished {before with pc:=0})
  refine ⟨t+1,after,?_,by omega,rfl,cache_pc_transfer hAfter (address 1)⟩
  exact execute_call 3 1 NLAIndividualReferenceSelectorWeightPost.postProgram
    (by decide) rfl before _ hp t he hh

theorem cell_correct (initial before : MachineState) (j : ℕ) (hn : 2 ≤ initial.indices 0)
    (hp : before.pc=address 1) (h : Cache initial j before) (hj : j < initial.indices 0) :
    ∃ ticks after,execute weightProgram ticks before=some after ∧
      ticks ≤ 10*depth initial+23 ∧ after.pc=address 1 ∧ Cache initial (j+1) after := by
  have hGuard : before.indices 114200<before.indices 0 := by rw [h.counter,h.stable.dimension];exact hj
  have heG : execute weightProgram 1 before=some {before with pc:=address 2} := by
    simpa only [if_pos hGuard] using guard_execute before hp
  obtain ⟨a,middle,heA,ha,hpc,hMiddle,hGamma,hWord⟩:=point_call initial
    {before with pc:=address 2} j hn rfl (cache_pc_transfer h (address 2)) hj
  obtain ⟨b,after,heB,hb,hEnd,hAfter⟩:=post_call initial middle j hpc hMiddle hGamma hWord
  refine ⟨1+(a+b),after,?_,by omega,hEnd,hAfter⟩
  rw [execute_add,heG,Option.bind_some,execute_add,heA,Option.bind_some]
  exact heB

end NLAIndividualReferenceSelectorWeightCell
end
