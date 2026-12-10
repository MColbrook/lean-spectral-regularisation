module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsParametersWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsABIWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsKernelFramesWork

@[expose] public section

/-! Actual real selector words are packed into literal-zero-imaginary
complex vectors; no interleaving premise is supplied by the main caller. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAPolynomialDegree NLAComplexSelectionMemory NLAIndividualMatrixVector
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState
  NLAIndividualRealComplexPack

theorem pack_stage {initial current : MachineState} (h : Persistent initial current)
    (sourceSlot outputSlot : ℕ) (hs : sourceSlot < 110100) (ho : outputSlot < 110100)
    (hSeparate : current.indices sourceSlot+initial.indices 0 ≤ current.indices outputSlot)
    (hLower : initial.indices 31 ≤ current.indices outputSlot)
    (hUpper : current.indices outputSlot+2*initial.indices 0 ≤ memoryEnd initial) :
    ∃ final,ChainExecution [program (packSetup sourceSlot outputSlot),packProgram] current
        (8*initial.indices 0+11) final ∧ Persistent initial final ∧
      readVector (initial.indices 0) final.memory (current.indices outputSlot)=
        (fun i=>(current.memory (current.indices sourceSlot+i.val):ℂ)) ∧
      (∀ a,a < current.indices outputSlot ∨ current.indices outputSlot+2*initial.indices 0 ≤ a →
        final.memory a=current.memory a) ∧
      (∀ r,2 ≤ r → final.registers r=current.registers r) := by
  let prepared:=run (packSetup sourceSlot outputSlot) {current with pc:=0}
  have hz : current.indices 110910=0 := h.parameters.constants.1
  have hN : current.indices 110000=initial.indices 0 := h.parameters.dimensions.1
  obtain ⟨hCount,hSource,hOutput⟩:=
    NLAIndividualAllocatedDirectionsABI.pack_values {current with pc:=0} sourceSlot outputSlot hs ho hz
  have hCount' : prepared.indices 110300=initial.indices 0 := hCount.trans hN
  have hSource' : prepared.indices 110301=current.indices sourceSlot := hSource
  have hOutput' : prepared.indices 110302=current.indices outputSlot := hOutput
  have hLayout : prepared.indices 110302+2*prepared.indices 110300 ≤ prepared.indices 110301 ∨
      prepared.indices 110301+prepared.indices 110300 ≤ prepared.indices 110302 := by
    right
    simpa only [hSource',hOutput',hCount'] using hSeparate
  have hSetup:=program_correct (packSetup sourceSlot outputSlot) {current with pc:=0} rfl
  have hPrepared : Persistent initial prepared :=
    (h.pc_transfer 0).run _ (setup_pack_safe sourceSlot outputSlot)
  have hPrepMemory : prepared.memory=current.memory := run_memory _ {current with pc:=0}
  have hPrepReals : prepared.registers=current.registers := run_reals _ {current with pc:=0}
  obtain ⟨final,he,hh,hpc,hWords,hMemory,hIndices,hReals⟩:=packProgram_correct {prepared with pc:=0} rfl hLayout
  have hm : ∀ a,a < current.indices outputSlot ∨ current.indices outputSlot+2*initial.indices 0 ≤ a →
      final.memory a=prepared.memory a := by simpa only [hOutput',hCount'] using hMemory
  have hi : ∀ i,i∉[110310,110311,110313,110314] → final.indices i=prepared.indices i := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    exact hIndices i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hFinal : Persistent initial final :=
    (hPrepared.pc_transfer 0).sparse_output (current.indices outputSlot) (2*initial.indices 0)
      [110310,110311,110313,110314] (by decide) hLower hUpper hi hm
      (fun r hr=>hReals r (by have hh:=protected_ge89 r hr;omega))
  refine ⟨final,?_,hFinal,?_,?_,?_⟩
  · have he' : execute packProgram (8*initial.indices 0+6) {prepared with pc:=0}=some final := by
      simpa only [hCount'] using he
    have hc : ChainExecution [program (packSetup sourceSlot outputSlot),packProgram] current
        (3+1+(8*initial.indices 0+6+1+0)) final :=
      .cons _ _ current prepared final 3 _ hSetup.1 hSetup.2.1
        (.cons _ [] prepared final final _ 0 he' hh (.nil final))
    simpa only [show 3+1+(8*initial.indices 0+6+1+0)=8*initial.indices 0+11 by omega] using hc
  · funext i
    have hw:=hWords i.val (by rw [hCount'];exact i.isLt)
    simp only [hSource',hOutput',hPrepMemory] at hw
    simpa only [readVector,readComplex,word] using hw
  · intro a ha
    exact (hm a ha).trans (congrFun hPrepMemory a)
  · intro r hr
    exact (hReals r hr).trans (congrFun hPrepReals r)

end NLAIndividualAllocatedDirectionsExecution
end
