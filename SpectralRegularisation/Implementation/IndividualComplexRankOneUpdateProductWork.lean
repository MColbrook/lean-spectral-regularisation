module

public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateABIWork
public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateDataWork

@[expose] public section

/-! Actual quadratic product of the internally constructed P and -t
arrays. Conditional meanings below are internal stage postconditions,
constructed by the outer/fill stages in the complete raw caller. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualComplexRankOneUpdateExecution
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAPolynomialDegree NLAMatrixMemoryRefinement
  NLAIndividualComplexRankOneUpdateCode NLAIndividualComplexRankOneUpdateState
  NLAIndividualComplexRankOneUpdateMeaning NLAIndividualComplexRankOneUpdateGeometry
  NLAIndividualComplexRankOneUpdateData

def productSources : List Program :=
  [program productSetup,NLAIndividualComplexBinaryReuse.binaryProgram .product]

theorem product_stage {q R : ℕ} {initial current : MachineState} (h : Persistent q R initial current)
    (hP : readMatrix current.memory (initial.indices 31) (initial.indices 0)=inputOuter initial)
    (hF : readMatrix current.memory (fillBase q R initial) (initial.indices 0)=Matrix.of (fun _ _=> -inputScalar initial)) :
    ∃ (productTicks : ℕ) (final : MachineState),
      ChainExecution productSources current (productTicks+6) final ∧
      productTicks ≤ 26*(initial.indices 0*initial.indices 0)+23 ∧ Persistent q R initial final ∧
      readMatrix final.memory (scaledBase q R initial) (initial.indices 0)= (-inputScalar initial) • inputOuter initial ∧
      (∀ a,a < scaledBase q R initial ∨ outputBase q R initial ≤ a → final.memory a=current.memory a) := by
  let prepared:=run productSetup {current with pc:=0}
  have hPrepared : Persistent q R initial prepared := (h.pc_transfer 0).run _ setup_product_safe
  have hProgram:=program_correct productSetup {current with pc:=0} rfl
  have hePrepared : execute (program productSetup) 4 {current with pc:=0}=some prepared := by
    simpa only [(assignment_lengths q R).2.2.2.2.1] using hProgram.1
  obtain ⟨hN0,hLeft0,hRight0,hOutput0⟩:=
    NLAIndividualComplexRankOneUpdateABI.product_values {current with pc:=0} h.parameters.constants.1
  have hN : prepared.indices 0=initial.indices 0*initial.indices 0 := hN0.trans h.parameters.dimensions.2.2.1
  have hLeft : prepared.indices 15=initial.indices 31 := hLeft0.trans h.parameters.pointers.1
  have hRight : prepared.indices 16=fillBase q R initial := hRight0.trans h.parameters.pointers.2.1
  have hOutput : prepared.indices 17=scaledBase q R initial := hOutput0.trans h.parameters.pointers.2.2.1
  have hb:=buffer_order q R initial
  have ho:=outer_covers q R initial
  have hA : initial.indices 31+2*(initial.indices 0*initial.indices 0) ≤ scaledBase q R initial := by omega
  have hB : fillBase q R initial+2*(initial.indices 0*initial.indices 0) ≤ scaledBase q R initial :=
    (next_buffers q R initial).1.le
  obtain ⟨productTicks,final,hExec,hHalted,hPc,hClock,hResult⟩:=
    NLAIndividualComplexBinaryReuse.binaryProgram_correct .product
      (initial.indices 0*initial.indices 0) (initial.indices 31) (fillBase q R initial) (scaledBase q R initial)
      (readComplex prepared.memory (initial.indices 31)) (readComplex prepared.memory (fillBase q R initial))
      hA hB (by trivial) {prepared with pc:=0} rfl hN hLeft hRight hOutput (fun _ _=>rfl) (fun _ _=>rfl)
  have hRawMemory : ∀ a,a < scaledBase q R initial ∨ outputBase q R initial ≤ a →
      final.memory a=prepared.memory a := by
    simpa only [(next_buffers q R initial).2.1] using hResult.memory
  have hLower : initial.indices 31 ≤ scaledBase q R initial := by omega
  have hUpper : outputBase q R initial ≤ endPointer q R (initial.indices 0) (initial.indices 31) := by
    rw [end_eq_final]
    exact hb.2.2.2
  have hFinal : Persistent q R initial final :=
    (hPrepared.pc_transfer 0).binary_output (scaledBase q R initial) (outputBase q R initial)
      hLower hUpper hResult.indices hRawMemory hResult.registers
  have hPrepMemory : prepared.memory=current.memory := run_memory _ _
  have hPPrepared : readMatrix prepared.memory (initial.indices 31) (initial.indices 0)=inputOuter initial := by
    simpa only [hPrepMemory] using hP
  have hFPrepared : readMatrix prepared.memory (fillBase q R initial) (initial.indices 0)=
      Matrix.of (fun _ _=> -inputScalar initial) := by simpa only [hPrepMemory] using hF
  have hWords : ∀ k,k < initial.indices 0*initial.indices 0 →
      readComplex final.memory (scaledBase q R initial) k=
        readComplex prepared.memory (initial.indices 31) k*readComplex prepared.memory (fillBase q R initial) k := by
    simpa only [NLAIndividualComplexBinaryReuse.value] using hResult.values
  have hMatrix:=scaled_matrix (initial.indices 0) _ _ _ prepared.memory final.memory
    (inputOuter initial) (inputScalar initial) hWords hPPrepared hFPrepared
  have hChain : ChainExecution productSources current (4+1+(productTicks+1+0)) final :=
    .cons _ _ current prepared final 4 _ hePrepared hProgram.2.1
      (.cons _ [] prepared final final productTicks 0 hExec hHalted (.nil final))
  refine ⟨productTicks,final,?_,?_,hFinal,hMatrix,?_⟩
  · simpa only [show 4+1+(productTicks+1+0)=productTicks+6 by omega] using hChain
  · simp only [NLAIndividualComplexBinaryReuse.timeBudget,NLAIndividualComplexBinaryReuse.clock] at hClock
    omega
  · intro a ha
    exact (hRawMemory a ha).trans (congrFun hPrepMemory a)

end NLAIndividualComplexRankOneUpdateExecution
end
