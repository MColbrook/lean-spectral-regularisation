module

public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateABIWork
public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateDataWork

@[expose] public section

/-! Actual fresh constant array -t, read from the retained ordinary
two-word complex scalar. No scalar value or norm promise is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualComplexRankOneUpdateExecution
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAPolynomialDegree NLAMatrixMemoryRefinement
  NLAIndividualComplexRankOneUpdateCode NLAIndividualComplexRankOneUpdateState
  NLAIndividualComplexRankOneUpdateMeaning NLAIndividualComplexRankOneUpdateGeometry
  NLAIndividualComplexRankOneUpdateData

def fillSources : List Program := [program fillSetup,scalarProgram,NLAComplexConstantFill.fillProgram]

theorem fill_stage {q R : ℕ} {initial current : MachineState} (h : Persistent q R initial current)
    (hT : initial.indices 111004+2 ≤ initial.indices 31) :
    ∃ final,ChainExecution fillSources current (6*(initial.indices 0*initial.indices 0)+14) final ∧
      Persistent q R initial final ∧
      readMatrix final.memory (fillBase q R initial) (initial.indices 0)=Matrix.of (fun _ _=> -inputScalar initial) ∧
      (∀ a,a < fillBase q R initial ∨ scaledBase q R initial ≤ a → final.memory a=current.memory a) := by
  let prepared:=run fillSetup {current with pc:=0}
  have hPrepared : Persistent q R initial prepared := (h.pc_transfer 0).run _ setup_fill_safe
  have hProgram:=program_correct fillSetup {current with pc:=0} rfl
  have hePrepared : execute (program fillSetup) 2 {current with pc:=0}=some prepared := by
    simpa only [(assignment_lengths q R).2.2.2.1] using hProgram.1
  obtain ⟨hN0,hBase0⟩:=NLAIndividualComplexRankOneUpdateABI.fill_values {current with pc:=0} h.parameters.constants.1
  have hN : prepared.indices 0=initial.indices 0*initial.indices 0 := hN0.trans h.parameters.dimensions.2.2.1
  have hBase : prepared.indices 16=fillBase q R initial := hBase0.trans h.parameters.pointers.2.1
  let negative:=scalarState {prepared with pc:=0}
  have hScalar:=scalar_correct {prepared with pc:=0} rfl
  have hNegative : Persistent q R initial negative := (hPrepared.pc_transfer 0).scalar
  have hStored : readComplex prepared.memory (prepared.indices 111004) 0=inputScalar initial :=
    retained_scalar hPrepared hT
  have hValue : (⟨negative.registers 8,negative.registers 9⟩:ℂ)= -inputScalar initial :=
    (scalar_value {prepared with pc:=0} (scalar_next (hPrepared.parameters.pc_transfer 0))).trans
      (congrArg (fun z : ℂ=> -z) hStored)
  obtain ⟨final,hExec,hHalted,hPc,hWords,hMemory,hIndices,hRegisters,hCount,hOutput,hCounter,hCursor⟩:=
    NLAComplexConstantFill.fillProgram_correct (initial.indices 0*initial.indices 0)
      (fillBase q R initial) (-inputScalar initial) {negative with pc:=0} rfl hN hBase hValue
  have hRawMemory : ∀ a,a < fillBase q R initial ∨ scaledBase q R initial ≤ a →
      final.memory a=negative.memory a := by
    simpa only [scaledBase] using hMemory
  have hb:=buffer_order q R initial
  have hUpper : scaledBase q R initial ≤ endPointer q R (initial.indices 0) (initial.indices 31) := by
    rw [end_eq_final]
    omega
  have hFinal : Persistent q R initial final :=
    (hNegative.pc_transfer 0).large_output (fillBase q R initial) (scaledBase q R initial) 4 0
      hb.1 hUpper (by decide) (by decide) hIndices hRawMemory (fun r hr=>congrFun hRegisters r)
  have hMatrix : readMatrix final.memory (fillBase q R initial) (initial.indices 0)=
      Matrix.of (fun _ _=> -inputScalar initial) := filled_matrix _ _ _ _ hWords
  have hChain : ChainExecution fillSources current
      (2+1+(5+1+((6*(initial.indices 0*initial.indices 0)+4)+1+0))) final :=
    .cons _ _ current prepared final 2 _ hePrepared hProgram.2.1
      (.cons _ _ prepared negative final 5 _ hScalar.1 hScalar.2
      (.cons _ [] negative final final (6*(initial.indices 0*initial.indices 0)+4) 0 hExec hHalted (.nil final)))
  refine ⟨final,?_,hFinal,hMatrix,?_⟩
  · simpa only [show 2+1+(5+1+((6*(initial.indices 0*initial.indices 0)+4)+1+0))=
      6*(initial.indices 0*initial.indices 0)+14 by omega] using hChain
  · intro a ha
    exact (hRawMemory a ha).trans (congrFun (run_memory fillSetup {current with pc:=0}) a)

end NLAIndividualComplexRankOneUpdateExecution
end
