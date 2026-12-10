module

public import SpectralRegularisation.Implementation.StructuredInverseDFSRetainedWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSRawFrameClientsWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSSecondCopy
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSRetained NLAStructuredInverseDFSRawFrames NLAStructuredInverseDFSRawFrameClients
  NLAStructuredInverseDFSPreparedNode

/-- The second child's result is copied from its actual ordinary output;
the stored Schur matrix and every retained parent equation are preserved. -/
theorem second_inverse_copy_trace (N n w base : ℕ) (hSize : N=n+n) (s : MachineState)
    (hCore : CoreInputs N n w base s) (hCache : CacheValues N n w base s)
    (hRetained : Retained (firstData N n w base) s.memory)
    (hLeft : readRect s.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n*
      readRect s.memory (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n=1)
    (hRight : readRect s.memory (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n*
      readRect s.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n=1) :
    ∃ ticks final, ChainExecution (NLAStructuredInverseDFSResultCopy.sources true) s ticks final ∧
      ticks ≤ NLAStructuredInverseDFSResultCopy.copyClock n ∧
      Retained (firstData N n w base) final.memory ∧
      RetainedFrame (firstData N n w base) s.memory final.memory ∧
      RawFrame (firstData N n w base) s.memory final.memory ∧
      readRect final.memory (secondInverse N n w base) n n*
        readRect final.memory (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n=1 ∧
      readRect final.memory (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n*
        readRect final.memory (secondInverse N n w base) n n=1 ∧
      readRect final.memory (secondInverse N n w base) n n=
        readRect s.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n ∧
      CoreInputs N n w base final ∧ CacheValues N n w base final ∧
      (∀ x, x < secondInverse N n w base ∨ secondInverse N n w base+2*n*n ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6000 ≤ i → i ≤ 6052 → final.indices i=s.indices i) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,final,he,ht,hCopy,hCoreF,hCacheF,hm,hiCore,hi,hr⟩ :=
    NLAStructuredInverseDFSResultCopy.copy_result_trace N n w base hSize true s hCore hCache
  change readRect final.memory (secondInverse N n w base) n n=
    readRect s.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n at hCopy
  have hInterval (x : ℕ) (hlo : base ≤ x) (hhi : x < secondInverse N n w base) : final.memory x=s.memory x :=
    hm x (Or.inl hhi)
  have hRetFrame := RetainedFrame.from_interval (firstData N n w base) s.memory final.memory base
    (secondInverse N n w base) (first_retained_bounds N n w base hSize) hInterval
  have hRetFinal := Retained.transfer (firstData N n w base) s.memory final.memory hRetained hRetFrame
  have hRaw : RawFrame (firstData N n w base) s.memory final.memory :=
    frame_from_write (firstData N n w base) s.memory final.memory (secondInverse N n w base) (2*n*n)
      (result_copy_separates_raw N n w base hSize true) hm
  have hSpan := first_retained_bounds N n w base hSize
    (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base),2*n*n) (by simp [retainedSpans,firstData])
  have hS := readRect_interval_frame s.memory final.memory base
    (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n (secondInverse N n w base)
    hSpan.1 hSpan.2 hInterval
  refine ⟨ticks,final,he,ht,hRetFinal,hRetFrame,hRaw,?_,?_,hCopy,hCoreF,hCacheF,hm,hiCore,hi,hr⟩
  · rw [hCopy,hS];exact hLeft
  · rw [hCopy,hS];exact hRight

end NLAStructuredInverseDFSSecondCopy

