module

public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateABIWork
public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateDataWork

@[expose] public section

/-! Actual charged header and allocated ordinary outer-product execution.
Only original stored-vector spans are used. The stage certificate and
the word/matrix meanings are produced internally by the checked code. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualComplexRankOneUpdateExecution
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAPolynomialDegree NLAMatrixMemoryRefinement NLAIndividualMatrixVector
  NLAIndividualComplexRankOneUpdateCode NLAIndividualComplexRankOneUpdateState
  NLAIndividualComplexRankOneUpdateMeaning NLAIndividualComplexRankOneUpdateGeometry
  NLAIndividualComplexRankOneUpdateData

def outerSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [program outerSetup,NLARootOldPoleOuterAllocated.outerProgram scheme]

theorem header_stage (q R : ℕ) (initial : MachineState) :
    ChainExecution [program (headerAssignments q R)] initial 242 (headerState q R initial) ∧
      Persistent q R initial (headerState q R initial) ∧
      (headerState q R initial).indices 0=initial.indices 0 ∧
      (headerState q R initial).indices 31=initial.indices 31 := by
  have hProgram:=program_correct (headerAssignments q R) {initial with pc:=0} rfl
  have he : execute (program (headerAssignments q R)) 241 {initial with pc:=0}=
      some (headerState q R initial) := by
    simpa only [(assignment_lengths q R).2.1,headerState] using hProgram.1
  exact ⟨.cons _ [] initial _ _ 241 0 he hProgram.2.1 (.nil _),
    Persistent.header q R initial,header_index_frame q R initial 0 (Or.inl (by decide)),
    header_index_frame q R initial 31 (Or.inl (by decide))⟩

theorem outer_stage {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {initial current : MachineState} (h : Persistent q R initial current)
    (hDimension : current.indices 0=initial.indices 0) (hFront : current.indices 31=initial.indices 31)
    (hU : initial.indices 111002+2*initial.indices 0 ≤ initial.indices 31)
    (hRow : initial.indices 111003+2*initial.indices 0 ≤ initial.indices 31) :
    ∃ (outerTicks : ℕ) (final : MachineState),
      ChainExecution (outerSources scheme) current (outerTicks+4) final ∧
      outerTicks ≤ (NLARootOldPoleOuterProduct.coefficient q R+21)*(initial.indices 0+1)^2 ∧
      Persistent q R initial final ∧
      readMatrix final.memory (initial.indices 31) (initial.indices 0)=inputOuter initial ∧
      (∀ a,a < initial.indices 31 ∨ fillBase q R initial ≤ a → final.memory a=current.memory a) := by
  let prepared:=run outerSetup {current with pc:=0}
  have hPrepared : Persistent q R initial prepared := (h.pc_transfer 0).run _ setup_outer_safe
  have hProgram:=program_correct outerSetup {current with pc:=0} rfl
  have hePrepared : execute (program outerSetup) 2 {current with pc:=0}=some prepared := by
    simpa only [(assignment_lengths q R).2.2.1] using hProgram.1
  obtain ⟨hLeft0,hRight0,hN0,hB0⟩:=
    NLAIndividualComplexRankOneUpdateABI.outer_values {current with pc:=0} h.parameters.constants.1
  have hLeft : prepared.indices 91094=initial.indices 111002 :=
    hLeft0.trans (h.parameters.input 111002 (by simp))
  have hRight : prepared.indices 91095=initial.indices 111003 :=
    hRight0.trans (h.parameters.input 111003 (by simp))
  have hN : prepared.indices 0=initial.indices 0 := hN0.trans hDimension
  have hB : prepared.indices 31=initial.indices 31 := hB0.trans hFront
  obtain ⟨outerTicks,final,hExec,hHalted,hClock,hResult⟩:=
    NLARootOldPoleOuterAllocated.outerProgram_correct scheme hq {prepared with pc:=0} rfl
      (by simpa only [hLeft,hN,hB] using hU) (by simpa only [hRight,hN,hB] using hRow)
  have hP : final.indices 106200=initial.indices 31 := hResult.output_pointer.trans hB
  have hE : final.indices 106201=fillBase q R initial := by
    simpa only [hN,hB,fillBase] using hResult.end_pointer
  have hEnd : final.indices 31=fillBase q R initial := hResult.frontier.trans hE
  have hMemory : ∀ a,a < initial.indices 31 ∨ fillBase q R initial ≤ a →
      final.memory a=prepared.memory a := by
    simpa only [hB,hEnd] using hResult.memory
  have hUpper : fillBase q R initial ≤ endPointer q R (initial.indices 0) (initial.indices 31) := by
    rw [end_eq_final]
    have hb:=buffer_order q R initial
    omega
  have hFinal : Persistent q R initial final :=
    (hPrepared.pc_transfer 0).outer_output (initial.indices 31) (fillBase q R initial) le_rfl hUpper
      hResult.indices hMemory hResult.reals
  have hUValues : ∀ i : Fin (initial.indices 0),
      readComplex prepared.memory (initial.indices 111002) i.val=inputU initial i := by
    have hw:=retained_u hPrepared hU
    rw [hPrepared.parameters.input 111002 (by simp)] at hw
    exact fun i=>congrFun hw i
  have hRowValues : ∀ i : Fin (initial.indices 0),
      readComplex prepared.memory (initial.indices 111003) i.val=inputRow initial i := by
    have hw:=retained_row hPrepared hRow
    rw [hPrepared.parameters.input 111003 (by simp)] at hw
    exact fun i=>congrFun hw i
  have hRawWords : ∀ i j : Fin (initial.indices 0),
      readComplex final.memory (initial.indices 31) (i.val*initial.indices 0+j.val)=
        readComplex prepared.memory (initial.indices 111002) i.val*
          readComplex prepared.memory (initial.indices 111003) j.val := by
    intro i j
    let ii : Fin (prepared.indices 0):=⟨i.val,by rw [hN];exact i.isLt⟩
    let jj : Fin (prepared.indices 0):=⟨j.val,by rw [hN];exact j.isLt⟩
    simpa only [ii,jj,hN,hP,hLeft,hRight] using hResult.words ii jj
  have hMatrix : readMatrix final.memory (initial.indices 31) (initial.indices 0)=inputOuter initial := by
    apply outer_matrix
    intro i j
    rw [hRawWords i j,hUValues i,hRowValues j]
  have hChain : ChainExecution (outerSources scheme) current
      (2+1+(outerTicks+1+0)) final :=
    .cons _ _ current prepared final 2 _ hePrepared hProgram.2.1
      (.cons _ [] prepared final final outerTicks 0 hExec hHalted (.nil final))
  refine ⟨outerTicks,final,?_,?_,hFinal,hMatrix,?_⟩
  · simpa only [show 2+1+(outerTicks+1+0)=outerTicks+4 by omega] using hChain
  · simpa only [hN] using hClock
  · intro a ha
    exact (hMemory a ha).trans (congrFun (run_memory outerSetup {current with pc:=0}) a)

end NLAIndividualComplexRankOneUpdateExecution
end
