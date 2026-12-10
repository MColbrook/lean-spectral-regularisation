module

public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateABIWork
public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateDataWork

@[expose] public section

/-! Actual final complex subtraction B-[-tP]=B+tP. The stored original
matrix is read from its retained prefix; no supplied output is used. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualComplexRankOneUpdateExecution
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAPolynomialDegree NLAMatrixMemoryRefinement
  NLAIndividualComplexRankOneUpdateCode NLAIndividualComplexRankOneUpdateState
  NLAIndividualComplexRankOneUpdateMeaning NLAIndividualComplexRankOneUpdateGeometry
  NLAIndividualComplexRankOneUpdateData

def differenceSources : List Program :=
  [program differenceSetup,NLAIndividualComplexBinaryReuse.binaryProgram .difference]

theorem difference_stage {q R : ℕ} {initial current : MachineState} (h : Persistent q R initial current)
    (hBSpan : initial.indices 111001+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hScaled : readMatrix current.memory (scaledBase q R initial) (initial.indices 0)=
      (-inputScalar initial) • inputOuter initial) :
    ∃ (differenceTicks : ℕ) (final : MachineState),
      ChainExecution differenceSources current (differenceTicks+6) final ∧
      differenceTicks ≤ 18*(initial.indices 0*initial.indices 0)+21 ∧ Persistent q R initial final ∧
      readMatrix final.memory (outputBase q R initial) (initial.indices 0)=
        inputB initial+inputScalar initial • inputOuter initial ∧
      (∀ a,a < outputBase q R initial ∨ finalBase q R initial ≤ a → final.memory a=current.memory a) := by
  let prepared:=run differenceSetup {current with pc:=0}
  have hPrepared : Persistent q R initial prepared := (h.pc_transfer 0).run _ setup_difference_safe
  have hProgram:=program_correct differenceSetup {current with pc:=0} rfl
  have hePrepared : execute (program differenceSetup) 4 {current with pc:=0}=some prepared := by
    simpa only [(assignment_lengths q R).2.2.2.2.2.1] using hProgram.1
  obtain ⟨hN0,hLeft0,hRight0,hOutput0⟩:=
    NLAIndividualComplexRankOneUpdateABI.difference_values {current with pc:=0} h.parameters.constants.1
  have hN : prepared.indices 0=initial.indices 0*initial.indices 0 := hN0.trans h.parameters.dimensions.2.2.1
  have hLeft : prepared.indices 15=initial.indices 111001 := hLeft0.trans (h.parameters.input 111001 (by simp))
  have hRight : prepared.indices 16=scaledBase q R initial := hRight0.trans h.parameters.pointers.2.2.1
  have hOutput : prepared.indices 17=outputBase q R initial := hOutput0.trans h.parameters.pointers.2.2.2.1
  have hb:=buffer_order q R initial
  have hLower : initial.indices 31 ≤ outputBase q R initial := by omega
  have hA : initial.indices 111001+2*(initial.indices 0*initial.indices 0) ≤ outputBase q R initial :=
    hBSpan.trans hLower
  have hB : scaledBase q R initial+2*(initial.indices 0*initial.indices 0) ≤ outputBase q R initial :=
    (next_buffers q R initial).2.1.le
  obtain ⟨differenceTicks,final,hExec,hHalted,hPc,hClock,hResult⟩:=
    NLAIndividualComplexBinaryReuse.binaryProgram_correct .difference
      (initial.indices 0*initial.indices 0) (initial.indices 111001) (scaledBase q R initial) (outputBase q R initial)
      (readComplex prepared.memory (initial.indices 111001)) (readComplex prepared.memory (scaledBase q R initial))
      hA hB (by trivial) {prepared with pc:=0} rfl hN hLeft hRight hOutput (fun _ _=>rfl) (fun _ _=>rfl)
  have hRawMemory : ∀ a,a < outputBase q R initial ∨ finalBase q R initial ≤ a →
      final.memory a=prepared.memory a := by
    simpa only [(next_buffers q R initial).2.2] using hResult.memory
  have hUpper : finalBase q R initial ≤ endPointer q R (initial.indices 0) (initial.indices 31) := by
    rw [end_eq_final]
  have hFinal : Persistent q R initial final :=
    (hPrepared.pc_transfer 0).binary_output (outputBase q R initial) (finalBase q R initial)
      hLower hUpper hResult.indices hRawMemory hResult.registers
  have hPrepMemory : prepared.memory=current.memory := run_memory _ _
  have hBPrepared : readMatrix prepared.memory (initial.indices 111001) (initial.indices 0)=inputB initial := by
    have hm:=retained_matrix hPrepared hBSpan
    rw [hPrepared.parameters.input 111001 (by simp)] at hm
    exact hm
  have hScaledPrepared : readMatrix prepared.memory (scaledBase q R initial) (initial.indices 0)=
      (-inputScalar initial) • inputOuter initial := by simpa only [hPrepMemory] using hScaled
  have hWords : ∀ k,k < initial.indices 0*initial.indices 0 →
      readComplex final.memory (outputBase q R initial) k=
        readComplex prepared.memory (initial.indices 111001) k-readComplex prepared.memory (scaledBase q R initial) k := by
    simpa only [NLAIndividualComplexBinaryReuse.value] using hResult.values
  have hMatrix:=updated_matrix (initial.indices 0) _ _ _ prepared.memory final.memory
    (inputB initial) (inputOuter initial) (inputScalar initial) hWords hBPrepared hScaledPrepared
  have hChain : ChainExecution differenceSources current (4+1+(differenceTicks+1+0)) final :=
    .cons _ _ current prepared final 4 _ hePrepared hProgram.2.1
      (.cons _ [] prepared final final differenceTicks 0 hExec hHalted (.nil final))
  refine ⟨differenceTicks,final,?_,?_,hFinal,hMatrix,?_⟩
  · simpa only [show 4+1+(differenceTicks+1+0)=differenceTicks+6 by omega] using hChain
  · simp only [NLAIndividualComplexBinaryReuse.timeBudget,NLAIndividualComplexBinaryReuse.clock] at hClock
    omega
  · intro a ha
    exact (hRawMemory a ha).trans (congrFun hPrepMemory a)

end NLAIndividualComplexRankOneUpdateExecution
end
