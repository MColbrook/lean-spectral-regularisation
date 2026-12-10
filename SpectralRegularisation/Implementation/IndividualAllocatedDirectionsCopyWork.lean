module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsParametersWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsABIWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsKernelFramesWork
public import SpectralRegularisation.Implementation.RootSeedTriangularJoinWork

@[expose] public section

/-! Actual two-kernel ordinary copy stage, with every setup and transfer
charged. Its source/count/output slots are the already computed header. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState

theorem copy_stage {initial current : MachineState} (h : Persistent initial current)
    (sourceSlot outputSlot countSlot : ℕ) (hs : 110000 ≤ sourceSlot) (ho : 110000 ≤ outputSlot)
    (hSeparate : current.indices outputSlot+current.indices countSlot ≤ current.indices sourceSlot ∨
      current.indices sourceSlot+current.indices countSlot ≤ current.indices outputSlot)
    (hLower : initial.indices 31 ≤ current.indices outputSlot)
    (hUpper : current.indices outputSlot+current.indices countSlot ≤ memoryEnd initial) :
    ∃ ticks final,
      ChainExecution [program (copySetup sourceSlot outputSlot countSlot),copyWordsProgram] current ticks final ∧
      ticks ≤ 6*current.indices countSlot+11 ∧ Persistent initial final ∧
      (∀ j,j < current.indices countSlot →
        final.memory (current.indices outputSlot+j)=current.memory (current.indices sourceSlot+j)) ∧
      (∀ a,a < current.indices outputSlot ∨ current.indices outputSlot+current.indices countSlot ≤ a →
        final.memory a=current.memory a) := by
  let prepared:=run (copySetup sourceSlot outputSlot countSlot) {current with pc:=0}
  have hz : current.indices 110910=0 := h.parameters.constants.1
  obtain ⟨hCount,hSource,hOutput⟩:=
    NLAIndividualAllocatedDirectionsABI.copy_values {current with pc:=0} sourceSlot outputSlot countSlot hs ho hz
  have hSetup:=program_correct (copySetup sourceSlot outputSlot countSlot) {current with pc:=0} rfl
  have hPrepared : Persistent initial prepared :=
    (h.pc_transfer 0).run _ (setup_copy_safe sourceSlot outputSlot countSlot)
  have hPrepMemory : prepared.memory=current.memory := run_memory _ {current with pc:=0}
  obtain ⟨tc,final,he,hh,hWords,hMemory,hFinalCount,hIndices,hClock⟩:=
    copyWordsProgram_correct (current.indices countSlot) (current.indices sourceSlot) (current.indices outputSlot)
      {prepared with pc:=0} rfl hCount hSource hOutput hSeparate
  have hReals:=NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 9 tc
    {prepared with pc:=0} final copy_real_writes he
  have hFinal : Persistent initial final :=
    (hPrepared.pc_transfer 0).large_output (current.indices outputSlot) (current.indices countSlot) 7 9
      (by decide) (by decide) hLower hUpper hIndices hMemory hReals
  let ticks:=3+1+(tc+1+0)
  refine ⟨ticks,final,?_,?_,hFinal,?_,?_⟩
  · exact .cons _ _ current prepared final 3 (tc+1+0) hSetup.1 hSetup.2.1
      (.cons _ [] prepared final final tc 0 he hh (.nil final))
  · dsimp only [ticks]
    omega
  · intro j hj
    exact (hWords j hj).trans (congrFun hPrepMemory _)
  · intro a ha
    exact (hMemory a ha).trans (congrFun hPrepMemory a)

end NLAIndividualAllocatedDirectionsExecution
end
