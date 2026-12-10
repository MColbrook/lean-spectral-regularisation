module

/- Attributed source port of PolynomialArrayInterpolationCopyWork; original pinned source SHA256 238cb6be0a9e067a1360be0c8f06f22c0654b094605b94e97c17091e6c4f1d5f. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayInterpolationDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialArrayInterpolationCopy
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialArrayInterpolationProgram NLAFFTClientPolynomialArrayInterpolationData

theorem copy_ready (E L source output row : ℕ) (s : MachineState)
    (hc : Cached E L source output row s) :
    let t := run copyAssignments {s with pc:=0}
    t.indices 0=2*L ∧ t.indices 15=s.indices 3116 ∧ t.indices 16=output+2*L*row := by
  simp [copyAssignments,run,applyAssignment,destination,value,hc.zero,hc.stride,hc.outputCursor]

theorem copied_coefficients (source target : ℕ → ℝ) (sourceBase output row L : ℕ)
    (p : Polynomial ℂ)
    (hCopy : ∀ z<2*L, target (output+2*L*row+z)=source (sourceBase+z))
    (hCoeffs : ∀ i<L, NLAPolynomialDegree.readComplex source sourceBase i=p.coeff i) :
    ∀ i<L, NLAPolynomialDegree.readComplex target output (row*L+i)=p.coeff i := by
  intro i hi
  rw [←hCoeffs i hi]
  have h : output+2*(row*L+i)=output+2*L*row+2*i := by ring
  apply Complex.ext <;> simp only [NLAPolynomialDegree.readComplex,h]
  · exact hCopy (2*i) (by omega)
  · simpa only [Nat.add_assoc] using hCopy (2*i+1) (by omega)

theorem copy_real_writes :
    NLARealRegisterFrames.programRealWritesBelow copyWordsProgram 32 := by
  simp [NLARealRegisterFrames.programRealWritesBelow,copyWordsProgram,NLARealRegisterFrames.registerDestination]

theorem copy_execute (k E L source output row : ℕ) (p : Polynomial ℂ)
    (s : MachineState) (hpc : s.pc=address k 6) (hc : Cached E L source output row s)
    (hr : row<E) (hLower : arena output E L ≤ s.indices 3116)
    (hCoeffs : ∀ i<L, NLAPolynomialDegree.readComplex s.memory (s.indices 3116) i=p.coeff i) :
    ∃ ticks t, execute (arrayProgram k) ticks s=some t ∧ t.pc=address k 8 ∧
      ticks ≤ 12*L+11 ∧ Cached E L source output row t ∧
      (∀ i<L, NLAPolynomialDegree.readComplex t.memory output (row*L+i)=p.coeff i) ∧
      (∀ z, z<output+2*L*row ∨ output+2*L*row+2*L ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 9760 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let u := run copyAssignments {s with pc:=0}
  let ready := callResult k 6 7 u
  obtain ⟨he,hh,hp⟩ := program_correct copyAssignments {s with pc:=0} rfl
  have hSetup := execute_call k 6 7 (NLANaturalIndexCode.program copyAssignments)
    (by decide) rfl s u hpc copyAssignments.length he hh
  obtain ⟨hCount,hSource,hDestination⟩ := copy_ready E L source output row s hc
  have hReadyMem : ready.memory=s.memory := run_memory copyAssignments {s with pc:=0}
  have hReadyReals : ready.registers=s.registers := run_reals copyAssignments {s with pc:=0}
  have hReadyHigh (i : ℕ) (hi : 9700 ≤ i) : ready.indices i=s.indices i := by
    change (run copyAssignments {s with pc:=0}).indices i=s.indices i
    apply run_index_outside
    simp only [copyAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro a ha
    rcases ha with rfl|rfl|rfl <;> simp only [destination] <;> omega
  have hOutputBound : output+2*L*row+2*L ≤ s.indices 3116 := by
    have h := output_row_before_temporary E L output row hr
    dsimp only [arena,nodeBase] at hLower
    omega
  obtain ⟨tc,final,hec,hhc,hCopy,hMem,hCountFinal,hIdx,htc⟩ :=
    copyWordsProgram_correct (2*L) (s.indices 3116) (output+2*L*row)
      {ready with pc:=0} rfl hCount hSource hDestination (Or.inl hOutputBound)
  have hReals := NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 32 tc
    {ready with pc:=0} final copy_real_writes hec
  have hCall := execute_call k 7 8 copyWordsProgram (by decide) rfl ready final rfl tc hec hhc
  have hExec : execute (arrayProgram k) (copyAssignments.length+1+(tc+1)) s=
      some (callResult k 7 8 final) := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hCall
  refine ⟨copyAssignments.length+1+(tc+1),callResult k 7 8 final,hExec,rfl,?_,?_,?_,?_,?_,?_⟩
  · simp only [copyAssignments,List.length_cons,List.length_nil]
    omega
  · apply cached_transfer E L source output row s _ hc
    intro i hi
    exact (hIdx i (by omega)).trans (hReadyHigh i hi)
  · apply copied_coefficients s.memory final.memory (s.indices 3116) output row L p
    · intro z hz
      exact (hCopy z hz).trans (congrFun hReadyMem (s.indices 3116+z))
    · exact hCoeffs
  · intro z hz
    exact (hMem z hz).trans (congrFun hReadyMem z)
  · intro i hi
    exact (hIdx i (by omega)).trans (hReadyHigh i (by omega))
  · intro i hi
    exact (hReals i hi).trans (congrFun hReadyReals i)

end NLAFFTClientPolynomialArrayInterpolationCopy
