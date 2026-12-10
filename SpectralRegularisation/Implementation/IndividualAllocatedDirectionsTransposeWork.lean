module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsParametersWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsABIWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsKernelFramesWork

@[expose] public section

/-! Actual setup plus plain transpose, reusing the independently reviewed
normalization transpose unchanged and with zero repeated kernel proof credit. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsExecution
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAMatrixMemoryRefinement NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState

theorem transpose_stage {initial current : MachineState} (h : Persistent initial current)
    (sourceSlot outputSlot : ℕ) (hs : 110000 ≤ sourceSlot) (ho : 110000 ≤ outputSlot)
    (hn : 1 ≤ initial.indices 0)
    (hSeparate : current.indices sourceSlot+2*(initial.indices 0*initial.indices 0) ≤ current.indices outputSlot)
    (hLower : initial.indices 31 ≤ current.indices outputSlot)
    (hUpper : current.indices outputSlot+2*(initial.indices 0*initial.indices 0) ≤ memoryEnd initial) :
    ∃ ticks final,
      ChainExecution [program (transposeSetup sourceSlot outputSlot),
        NLAOrdinaryRectangularTransposeProgram.transposeProgram] current ticks final ∧
      ticks ≤ initial.indices 0*(11*initial.indices 0+21)+22 ∧ Persistent initial final ∧
      readMatrix final.memory (current.indices outputSlot) (initial.indices 0)=
        (readMatrix current.memory (current.indices sourceSlot) (initial.indices 0)).transpose ∧
      (∀ a,a < current.indices outputSlot ∨ current.indices outputSlot+2*(initial.indices 0*initial.indices 0) ≤ a →
        final.memory a=current.memory a) := by
  let prepared:=run (transposeSetup sourceSlot outputSlot) {current with pc:=0}
  have hz : current.indices 110910=0 := h.parameters.constants.1
  have hN : current.indices 110000=initial.indices 0 := h.parameters.dimensions.1
  obtain ⟨hRows,hCols,hSource,hOutput⟩:=
    NLAIndividualAllocatedDirectionsABI.transpose_values {current with pc:=0} sourceSlot outputSlot hs ho hz
  have hInput : NLAOrdinaryRectangularTransposeData.Inputs (initial.indices 0) (initial.indices 0)
      (current.indices sourceSlot) (current.indices outputSlot) {prepared with pc:=0} :=
    ⟨hRows.trans hN,hCols.trans hN,hSource,hOutput⟩
  have hSpan : NLARootSeedColumnTransposeExact.DisjointSpan (initial.indices 0) (initial.indices 0)
      (current.indices sourceSlot) (current.indices outputSlot) :=
    Or.inr ⟨by simpa only [Nat.mul_assoc] using hSeparate,hn⟩
  have hSetup:=program_correct (transposeSetup sourceSlot outputSlot) {current with pc:=0} rfl
  have hPrepared : Persistent initial prepared :=
    (h.pc_transfer 0).run _ (setup_transpose_safe sourceSlot outputSlot)
  have hPrepMemory : prepared.memory=current.memory := run_memory _ {current with pc:=0}
  obtain ⟨tc,final,he,hh,hpc,hClock,h0,h1,h16,h17,hWords,hMemory,hIndices,hReals⟩:=
    NLARootSeedColumnTransposeExact.transposeProgram_correct (initial.indices 0) (initial.indices 0)
      (current.indices sourceSlot) (current.indices outputSlot) hSpan {prepared with pc:=0} rfl hInput
  have hm : ∀ a,a < current.indices outputSlot ∨ current.indices outputSlot+2*(initial.indices 0*initial.indices 0) ≤ a →
      final.memory a=prepared.memory a := by simpa only [Nat.mul_assoc] using hMemory
  have hFinal : Persistent initial final :=
    (hPrepared.pc_transfer 0).large_output (current.indices outputSlot) (2*(initial.indices 0*initial.indices 0))
      3260 1 (by decide) (by decide) hLower hUpper hIndices hm hReals
  let ticks:=4+1+(tc+1+0)
  refine ⟨ticks,final,?_,?_,hFinal,?_,?_⟩
  · exact .cons _ _ current prepared final 4 (tc+1+0) hSetup.1 hSetup.2.1
      (.cons _ [] prepared final final tc 0 he hh (.nil final))
  · dsimp only [ticks]
    change tc ≤ initial.indices 0*(11*initial.indices 0+21)+16 at hClock
    omega
  · ext i j
    have hw:=hWords i.val i.isLt j.val j.isLt
    simpa only [readMatrix,Matrix.transpose_apply,NLAMatrixBlockGather.complexWord,
      NLAToomStridedGather.complexWord,hPrepMemory] using hw
  · intro a ha
    exact (hm a ha).trans (congrFun hPrepMemory a)

end NLAIndividualAllocatedDirectionsExecution
end
