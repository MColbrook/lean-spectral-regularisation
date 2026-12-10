module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsParametersWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsABIWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsKernelFramesWork

@[expose] public section

/-! Actual in-place coordinate floor from computed theta and sigma1.
Every setup, guard and chain transition is included. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAPolynomialDegree NLAComplexSelectionMemory NLAIndividualMatrixVector
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState
  NLAIndividualCoordinateAdjustment NLAIndividualCoordinateMap

theorem map_stage {initial current : MachineState} (h : Persistent initial current)
    (sourceSlot : ℕ) (hs : sourceSlot < 110100) (hSigma : current.registers 191=1)
    (hLower : initial.indices 31 ≤ current.indices sourceSlot)
    (hUpper : current.indices sourceSlot+2*initial.indices 0 ≤ memoryEnd initial) :
    ∃ final,ChainExecution [program (mapSetup sourceSlot),mapProgram] current
        (17*initial.indices 0+10) final ∧ Persistent initial final ∧
      readVector (initial.indices 0) final.memory (current.indices sourceSlot)=
        (fun i=>coordinateFloor (current.registers 190)
          (readVector (initial.indices 0) current.memory (current.indices sourceSlot) i)) ∧
      (∀ a,a < current.indices sourceSlot ∨ current.indices sourceSlot+2*initial.indices 0 ≤ a →
        final.memory a=current.memory a) ∧
      (∀ r,6 ≤ r → final.registers r=current.registers r) := by
  let prepared:=run (mapSetup sourceSlot) {current with pc:=0}
  have hz : current.indices 110910=0 := h.parameters.constants.1
  have hN : current.indices 110000=initial.indices 0 := h.parameters.dimensions.1
  obtain ⟨hCount,hSource,hOutput⟩:=
    NLAIndividualAllocatedDirectionsABI.map_values {current with pc:=0} sourceSlot hs hz
  have hCount' : prepared.indices 110200=initial.indices 0 := hCount.trans hN
  have hSource' : prepared.indices 110201=current.indices sourceSlot := hSource
  have hOutput' : prepared.indices 110202=current.indices sourceSlot := hOutput
  have hLayout : prepared.indices 110202+2*prepared.indices 110200 ≤ prepared.indices 110201 ∨
      prepared.indices 110201+2*prepared.indices 110200 ≤ prepared.indices 110202 ∨
      prepared.indices 110201=prepared.indices 110202 := Or.inr (Or.inr (hSource.trans hOutput.symm))
  have hSetup:=program_correct (mapSetup sourceSlot) {current with pc:=0} rfl
  have hPrepared : Persistent initial prepared := (h.pc_transfer 0).run _ (setup_map_safe sourceSlot)
  have hPrepMemory : prepared.memory=current.memory := run_memory _ {current with pc:=0}
  have hPrepReals : prepared.registers=current.registers := run_reals _ {current with pc:=0}
  obtain ⟨final,he,hh,hpc,hWords,hMemory,hIndices,hReals⟩:=mapProgram_correct {prepared with pc:=0} rfl hLayout
  have hm : ∀ a,a < current.indices sourceSlot ∨ current.indices sourceSlot+2*initial.indices 0 ≤ a →
      final.memory a=prepared.memory a := by simpa only [hOutput',hCount'] using hMemory
  have hi : ∀ i,i∉[110210,110211,110213,110214] → final.indices i=prepared.indices i := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
    exact hIndices i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hFinal : Persistent initial final :=
    (hPrepared.pc_transfer 0).sparse_output (current.indices sourceSlot) (2*initial.indices 0)
      [110210,110211,110213,110214] (by decide) hLower hUpper hi hm
      (fun r hr=>hReals r (by have hh:=protected_ge89 r hr;omega))
  refine ⟨final,?_,hFinal,?_,?_,?_⟩
  · have he' : execute mapProgram (17*initial.indices 0+5) {prepared with pc:=0}=some final := by
      simpa only [hCount'] using he
    have hc : ChainExecution [program (mapSetup sourceSlot),mapProgram] current
        (3+1+(17*initial.indices 0+5+1+0)) final :=
      .cons _ _ current prepared final 3 _ hSetup.1 hSetup.2.1
        (.cons _ [] prepared final final _ 0 he' hh (.nil final))
    simpa only [show 3+1+(17*initial.indices 0+5+1+0)=17*initial.indices 0+10 by omega] using hc
  · funext i
    have hw:=hWords i.val (by rw [hCount'];exact i.isLt)
    simp only [hSource',hOutput',hPrepMemory,hPrepReals,hSigma,mapValue_floor] at hw
    simpa only [readVector,readComplex,word] using hw
  · intro a ha
    exact (hm a ha).trans (congrFun hPrepMemory a)
  · intro r hr
    exact (hReals r hr).trans (congrFun hPrepReals r)

end NLAIndividualAllocatedDirectionsExecution
end
