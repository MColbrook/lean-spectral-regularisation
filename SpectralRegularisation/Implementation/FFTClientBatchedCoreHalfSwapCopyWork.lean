module

/- Attributed source port of BatchedCoreHalfSwapCopyWork; original pinned source SHA256 cacf6faeb3abb3a20dca65728d2b9b6e292c4aa51ff6d35397a8c167bff9f5c7. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreHalfSwapControlWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreHalfSwapCopy
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreHalfSwapProgram NLAFFTClientBatchedCoreHalfSwapData

theorem half_copy_execute (high : Bool) (E h source output row : ℕ)
    (s : MachineState) (hr : row<E) (hBefore : source+4*h*E ≤ output)
    (hpc : s.pc=address (if high then 2 else 4)) (hc : Cached E h source output row s) :
    ∃ ticks t, execute swapProgram ticks s=some t ∧
      t.pc=address (if high then 4 else 6) ∧ ticks ≤ 12*h+11 ∧
      Cached E h source output row t ∧
      (∀ z<2*h,
        t.memory (output+4*h*row+(if high then 0 else 2*h)+z)=
          s.memory (source+4*h*row+(if high then 2*h else 0)+z)) ∧
      (∀ z, z<output+4*h*row+(if high then 0 else 2*h) ∨
        output+4*h*row+(if high then 0 else 2*h)+2*h ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 12300 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let assignments := if high then highAssignments else lowAssignments
  let setupBlock := if high then 2 else 4
  let copyBlock := if high then 3 else 5
  let nextBlock := if high then 4 else 6
  let src := source+4*h*row+(if high then 2*h else 0)
  let dst := output+4*h*row+(if high then 0 else 2*h)
  let u := run assignments {s with pc:=0}
  let ready := callResult setupBlock copyBlock u
  have hBlock : block setupBlock=call setupBlock copyBlock (NLANaturalIndexCode.program assignments) := by
    cases high <;> rfl
  obtain ⟨he,hh,hp⟩ := program_correct assignments {s with pc:=0} rfl
  have hSetup := execute_call setupBlock copyBlock (NLANaturalIndexCode.program assignments)
    (by cases high <;> decide) hBlock s u hpc assignments.length he hh
  have hReady : ready.indices 0=2*h ∧ ready.indices 15=src ∧ ready.indices 16=dst := by
    cases high <;>
      simp [ready,u,assignments,src,dst,setupBlock,copyBlock,callResult,highAssignments,
        lowAssignments,run,applyAssignment,destination,value,relocateState,
        hc.halfWords,hc.sourceCursor,hc.outputCursor,hc.zero]
  have hReadyMem : ready.memory=s.memory := run_memory assignments {s with pc:=0}
  have hReadyReals : ready.registers=s.registers := run_reals assignments {s with pc:=0}
  have hReadyHigh (i : ℕ) (hi : 12300 ≤ i) : ready.indices i=s.indices i := by
    change (run assignments {s with pc:=0}).indices i=s.indices i
    apply run_index_outside
    intro a ha
    cases high <;> simp [assignments,highAssignments,lowAssignments] at ha
    all_goals rcases ha with rfl|rfl|rfl <;> simp only [destination] <;> omega
  have hRow : source+4*h*row+4*h ≤ output := by
    have hm := Nat.mul_le_mul_left (4*h) (show row+1 ≤ E by omega)
    nlinarith
  have hSeparate : src+2*h ≤ dst := by cases high <;> dsimp [src,dst] <;> omega
  obtain ⟨tc,final,hec,hhc,hCopy,hMem,hDim,hIdx,htc⟩ := copyWordsProgram_correct
    (2*h) src dst {ready with pc:=0} rfl hReady.1 hReady.2.1 hReady.2.2 (Or.inr hSeparate)
  have hReals := NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 32 tc
    {ready with pc:=0} final NLAFFTClientPolynomialArrayInterpolationCopy.copy_real_writes hec
  have hCopyBlock : block copyBlock=call copyBlock nextBlock copyWordsProgram := by cases high <;> rfl
  have hCall := execute_call copyBlock nextBlock copyWordsProgram
    (by cases high <;> decide) hCopyBlock ready final rfl tc hec hhc
  have hExec : execute swapProgram (assignments.length+1+(tc+1)) s=
      some (callResult copyBlock nextBlock final) := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hCall
  refine ⟨assignments.length+1+(tc+1),callResult copyBlock nextBlock final,hExec,rfl,?_,?_,?_,?_,?_,?_⟩
  · have hn : assignments.length=3 := by cases high <;> rfl
    omega
  · apply cached_transfer E h source output row s _ hc
    intro i hi
    exact (hIdx i (by omega)).trans (hReadyHigh i hi)
  · intro z hz
    exact (hCopy z hz).trans (congrFun hReadyMem (src+z))
  · intro z hz
    exact (hMem z hz).trans (congrFun hReadyMem z)
  · intro i hi
    exact (hIdx i (by omega)).trans (hReadyHigh i hi)
  · intro i hi
    exact (hReals i hi).trans (congrFun hReadyReals i)

end NLAFFTClientBatchedCoreHalfSwapCopy
