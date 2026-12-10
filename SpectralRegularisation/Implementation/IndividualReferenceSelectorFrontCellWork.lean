module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorFrontPointFrameWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorFrontPostCacheWork

@[expose] public section

/-! One complete actual all-point iteration. The point result and the
post-score words are constructed by executing their fixed ordinary code. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorFrontCell
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorFrontProgram NLAIndividualReferenceSelectorFrontData

theorem point_call (initial before : MachineState) (j : ℕ)
    (hn : 2 ≤ initial.indices 0) (hb : SourcesBefore initial)
    (hp : before.pc=address 3) (h : Cache initial j before) (hj : j < initial.indices 0) :
    ∃ ticks after,execute frontProgram ticks before=some after ∧
      ticks ≤ 50*(initial.indices 0+1)+1 ∧ after.pc=address 4 ∧ Cache initial j after ∧
      readComplex after.memory (initial.indices 31) j=
        (gapSq (initial.indices 0) initial.memory (initial.indices 114001) j:ℂ) ∧
      readComplex after.memory (initial.indices 31+2*initial.indices 0) j=
        (NLAIndividualReferenceSelector.score initial j:ℂ) := by
  have h0:=cache_pc_transfer h 0
  have hSep:=NLAIndividualReferenceSelectorFrontMeaning.point_separate h0 hj
  obtain ⟨t,pointAfter,he,hh,hpc,ht,hResult⟩:=
    NLAIndividualReferenceSelectorPointRoot.pointProgram_correct {before with pc:=0} rfl (Or.inl hSep)
  have hAfter:=NLAIndividualReferenceSelectorFrontPointFrame.point_cache h0 hResult hj
  have hWords:=NLAIndividualReferenceSelectorFrontMeaning.point_words h0 hn hb hj hResult
  let after:=callResult 4 pointAfter
  refine ⟨t+1,after,?_,?_,rfl,cache_pc_transfer hAfter (address 4),hWords.1,hWords.2⟩
  · exact execute_call 3 4 NLAIndividualReferenceSelectorPointProgram.pointProgram
      (by decide) rfl before pointAfter hp t he hh
  · have ht' : t ≤ 50*(initial.indices 0+1) := by simpa only [h.count] using ht
    omega

theorem post_call (initial before : MachineState) (j : ℕ)
    (hp : before.pc=address 4) (h : Cache initial j before)
    (hGap : readComplex before.memory (initial.indices 31) j=
      (gapSq (initial.indices 0) initial.memory (initial.indices 114001) j:ℂ))
    (hScore : readComplex before.memory (initial.indices 31+2*initial.indices 0) j=
      (NLAIndividualReferenceSelector.score initial j:ℂ)) :
    ∃ ticks after,execute frontProgram ticks before=some after ∧ ticks ≤ 10 ∧
      after.pc=address 2 ∧ Cache initial (j+1) after := by
  obtain ⟨t,ht,he,hh⟩:=NLAIndividualReferenceSelectorFrontPost.program_correct
    {before with pc:=0} rfl h.one h.two
  let after:=callResult 2 (NLAIndividualReferenceSelectorFrontPost.finished {before with pc:=0})
  have hAfter:=NLAIndividualReferenceSelectorFrontPostCache.post_cache (cache_pc_transfer h 0) hGap hScore
  refine ⟨t+1,after,?_,by omega,rfl,cache_pc_transfer hAfter (address 2)⟩
  exact execute_call 4 2 NLAIndividualReferenceSelectorFrontPost.postProgram
    (by decide) rfl before _ hp t he hh

theorem cell_correct (initial before : MachineState) (j : ℕ)
    (hn : 2 ≤ initial.indices 0) (hb : SourcesBefore initial)
    (hp : before.pc=address 2) (h : Cache initial j before) (hj : j < initial.indices 0) :
    ∃ ticks after,execute frontProgram ticks before=some after ∧
      ticks ≤ 50*(initial.indices 0+1)+12 ∧ after.pc=address 2 ∧ Cache initial (j+1) after := by
  have hGuard : before.indices 114106<before.indices 114100 := by
    rw [h.counter,h.count]
    exact hj
  have heG : execute frontProgram 1 before=some {before with pc:=address 3} := by
    simpa only [if_pos hGuard] using guard_execute before hp
  obtain ⟨a,middle,heA,ha,hpc,hMiddle,hGap,hScore⟩:=point_call initial
    {before with pc:=address 3} j hn hb rfl (cache_pc_transfer h (address 3)) hj
  obtain ⟨b,after,heB,hb,hEnd,hAfter⟩:=post_call initial middle j hpc hMiddle hGap hScore
  refine ⟨1+(a+b),after,?_,by omega,hEnd,hAfter⟩
  rw [execute_add,heG,Option.bind_some,execute_add,heA,Option.bind_some]
  exact heB

end NLAIndividualReferenceSelectorFrontCell
end
