module

public import SpectralRegularisation.Implementation.StructuredInverseDFSSchurCallWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSRawFrameClientsWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSFirstParent
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseSchurModel NLAStructuredInverseSchurRepresentation
  NLAStructuredInverseDFSRawFrames NLAStructuredInverseDFSRawFrameClients NLAStructuredInverseDFSRetained
  NLAStructuredInverseDFSChildModel NLAStructuredInverseDFSSchurCall
open scoped ComplexOrder

def firstParentSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  NLAStructuredInverseDFSResultCopy.sources false++schurCallSources scheme

def firstParentClock (q R N n w base : ℕ) : ℕ :=
  NLAStructuredInverseDFSResultCopy.copyClock n+schurCallClock q R N n w base

/-- This actual parent phase copies the first child's computed inverse from
ordinary memory, then constructs the positive Schur data and retained equations.
The whole subtree proof will derive the child inverse hypotheses by induction. -/
theorem first_parent_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (N n w base : ℕ) (hSize : N=n+n) (s : MachineState)
    (hCore : CoreInputs N n w base s) (hCache : CacheValues N n w base s) (M : CMatrix n)
    (hChildLeft : readRect s.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n*M=1)
    (hChildRight : M*readRect s.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n=1)
    (hDisp : OriginalDisplacement (firstData N n w base) s.memory M)
    (hPositive : (fromBlocks M (readRect s.memory (upper N n w base) n n)
      (readRect s.memory (lower N n w base) n n) (readRect s.memory (lowerRight N n w base) n n)).PosDef)
    (hApart : ∀ i j : Fin n, leftValues (firstData N n w base) s.memory i ≠ rightValues (firstData N n w base) s.memory j)
    (hInjective : Function.Injective (rightValues (firstData N n w base) s.memory)) :
    ∃ ticks final, ChainExecution (firstParentSources scheme) s ticks final ∧ ticks ≤ firstParentClock q R N n w base ∧
      SourceCertificate N n w base true final.memory ∧ Retained (firstData N n w base) final.memory ∧
      RawFrame (firstData N n w base) s.memory final.memory ∧
      readRect final.memory (principal N n w base) n n=
        readRect s.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n ∧
      CoreInputs N n w base final ∧ CacheValues N n w base final ∧
      (∀ x, (x < principal N n w base ∨ principal N n w base+2*n*n ≤ x) →
        (x < firstBase N n w base ∨ NLAStructuredInverseSchurTrace.workspaceEnd q R (firstData N n w base) ≤ x) →
          final.memory x=s.memory x) ∧
      (∀ i, 6000 ≤ i → i ≤ 6052 → final.indices i=s.indices i) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨tCopy,copied,heCopy,htCopy,hCopy,hCoreCopy,hCacheCopy,hmCopy,hiCoreCopy,hiCopy,hrCopy⟩ :=
    NLAStructuredInverseDFSResultCopy.copy_result_trace N n w base hSize false s hCore hCache
  change readRect copied.memory (principal N n w base) n n=
    readRect s.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n at hCopy
  have hRawCopy : RawFrame (firstData N n w base) s.memory copied.memory :=
    frame_from_write (firstData N n w base) s.memory copied.memory (principal N n w base) (2*n*n)
      (result_copy_separates_raw N n w base hSize false) hmCopy
  obtain ⟨hLeftNodes,hRightNodes⟩ := RawFrame.nodes (firstData N n w base) s.memory copied.memory hRawCopy
  have hKLeft : readRect copied.memory (principal N n w base) n n*M=1 := by rw [hCopy];exact hChildLeft
  have hKRight : M*readRect copied.memory (principal N n w base) n n=1 := by rw [hCopy];exact hChildRight
  have hDispCopy := transfer_displacement (firstData N n w base) s.memory copied.memory M hDisp hRawCopy
  have hPosCopy := RawFrame.positive_block (firstData N n w base) s.memory copied.memory M hRawCopy hPositive
  have hApartCopy : ∀ i j : Fin n, leftValues (firstData N n w base) copied.memory i ≠ rightValues (firstData N n w base) copied.memory j := by
    rw [hLeftNodes,hRightNodes];exact hApart
  have hInjCopy : Function.Injective (rightValues (firstData N n w base) copied.memory) := by
    rw [hRightNodes];exact hInjective
  obtain ⟨tSchur,final,heSchur,htSchur,hPosS,hDispS,hS,hP,hQ,hLive,hCoreFinal,hCacheFinal,hmSchur,hiSchur,hrSchur⟩ :=
    schur_call_trace scheme hq N n w base hSize copied hCoreCopy hCacheCopy M
      hKLeft hKRight hDispCopy hPosCopy hApartCopy hInjCopy
  have hLayout := firstData_layout N n w base hSize
  have hNodes := LiveValues.nodes (firstData N n w base) copied.memory final hLive hLayout
  have hInjFinal : Function.Injective (rightValues (firstData N n w base) final.memory) := by
    rw [hNodes.2];exact hInjCopy
  have hSource := second_source_certificate N n w base final.memory hPosS hDispS hInjFinal
  have hRetained := retained_of_schur (firstData N n w base) copied.memory final hLayout hLive hP hQ hS
  have hRawSchur : RawFrame (firstData N n w base) copied.memory final.memory :=
    RawFrame.from_interval (firstData N n w base) copied.memory final.memory base (firstBase N n w base)
      (first_raw_bounds N n w base hSize) (by intro x hlo hhi;exact hmSchur x (Or.inl hhi))
  have hKFinal : readRect final.memory (principal N n w base) n n=
      readRect s.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n :=
    (NLASkinnyDenseSetup.readRect_low_frame copied.memory final.memory (principal N n w base) n n
      (firstBase N n w base) hLayout.1 (by intro x hx;exact hmSchur x (Or.inl hx))).trans hCopy
  refine ⟨tCopy+tSchur,final,NLAMatrixLinearForms.chainExecution_append heCopy heSchur,Nat.add_le_add htCopy htSchur,
    hSource,hRetained,RawFrame.trans (firstData N n w base) s.memory copied.memory final.memory hRawCopy hRawSchur,
    hKFinal,hCoreFinal,hCacheFinal,?_,?_,?_,?_⟩
  · intro x hCopyOut hSchurOut;exact (hmSchur x hSchurOut).trans (hmCopy x hCopyOut)
  · intro i hlo hhi;exact (hiSchur i hlo).trans (hiCoreCopy i hlo hhi)
  · intro i hlo;exact (hiSchur i (by omega)).trans (hiCopy i hlo)
  · intro i hlo;exact (hrSchur i hlo).trans (hrCopy i (by omega))

end NLAStructuredInverseDFSFirstParent
