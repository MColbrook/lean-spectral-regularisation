module

/- Attributed source port of PolynomialArrayEvaluationCopyWork; original pinned source SHA256 92e2feb1b22adad6ad57cff8ca746aea05cf141b3d8aa418e041dc31e637d7c5. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayEvaluationScalarWork

@[expose] public section

/-! Charged copy-out of a scalar evaluation row. The scalar workspace is
above every output row, so its result can be copied without an alias oracle. -/
noncomputable section
namespace NLAFFTClientPolynomialArrayEvaluationCopy
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialArrayEvaluationProgram NLAFFTClientPolynomialArrayEvaluationData
open NLAFFTClientPolynomialArrayEvaluationScalar

theorem copy_ready (E N m cb ob nb B j : ℕ) (s : MachineState)
    (hc : Cached E N m cb ob nb B j s) :
    let t := run copyAssignments s
    t.indices 0=2*m ∧ t.indices 15=s.indices 2636 ∧
      t.indices 16=ob+2*j*m ∧ Cached E N m cb ob nb B j t := by
  have hi (i : ℕ) (h : 7000 ≤ i) :
      (run copyAssignments s).indices i=s.indices i := by
    apply run_index_outside
    simp only [copyAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro a ha
    rcases ha with rfl|rfl|rfl <;> simp only [destination] <;> omega
  refine ⟨?_,?_,?_,cached_transfer E N m cb ob nb B j s _ hc hi⟩ <;>
    simp [copyAssignments,run,applyAssignment,destination,value,
      hc.zero,hc.outputStride,hc.outputCursor]

theorem copy_real_writes :
    NLARealRegisterFrames.programRealWritesBelow copyWordsProgram 32 := by
  simp [NLARealRegisterFrames.programRealWritesBelow,copyWordsProgram,
    NLARealRegisterFrames.registerDestination]

theorem copy_execute (k E N m cb ob nb B j : ℕ)
    (p : Polynomial ℂ) (s : MachineState) (hpc : s.pc=address k 4)
    (hc : Cached E N m cb ob nb B j s)
    (hBeforeArena : ob+2*j*m+2*m ≤ B) (hLower : B ≤ s.indices 2636)
    (hValues : ∀ i < m,
      NLAPolynomialDegree.readComplex s.memory (s.indices 2636) i=p.eval (i:ℂ)) :
    ∃ ticks t, execute (arrayProgram k) ticks s=some t ∧ t.pc=address k 6 ∧
      ticks ≤ 12*m+11 ∧ Cached E N m cb ob nb B j t ∧
      (∀ i < m,
        NLAPolynomialDegree.readComplex t.memory ob (j*m+i)=p.eval (i:ℂ)) ∧
      (∀ z, (z<ob+2*j*m ∨ ob+2*j*m+2*m ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 7020 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let u := run copyAssignments {s with pc:=0}
  let ready := callResult k 4 5 u
  obtain ⟨he,hh,hpSetup⟩ := program_correct copyAssignments {s with pc:=0} rfl
  have hSetup := execute_call k 4 5 (NLANaturalIndexCode.program copyAssignments)
    (by decide) rfl s u hpc copyAssignments.length he hh
  have hCache0 : Cached E N m cb ob nb B j {s with pc:=0} := by
    rcases hc with ⟨he,hn,hm,hc,ho,hnb,hb,hj,hz,h1,hcn,hom⟩
    exact ⟨he,hn,hm,hc,ho,hnb,hb,hj,hz,h1,hcn,hom⟩
  obtain ⟨hCount,hSource,hDestination,hCache⟩ :=
    copy_ready E N m cb ob nb B j {s with pc:=0} hCache0
  have hReadyMem : ready.memory=s.memory := run_memory copyAssignments {s with pc:=0}
  have hReadyReals : ready.registers=s.registers := run_reals copyAssignments {s with pc:=0}
  have hReadyHigh (i : ℕ) (hi : 7000 ≤ i) : ready.indices i=s.indices i := by
    change (run copyAssignments {s with pc:=0}).indices i=s.indices i
    apply run_index_outside
    simp only [copyAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro a ha
    rcases ha with rfl|rfl|rfl <;> simp only [destination] <;> omega
  obtain ⟨tc,final,hec,hhc,hCopy,hMem,hCountFinal,hIdx,htc⟩ :=
    copyWordsProgram_correct (2*m) (s.indices 2636) (ob+2*j*m)
      {ready with pc:=0} rfl hCount hSource hDestination (Or.inl (by omega))
  have hReals := NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 32 tc
    {ready with pc:=0} final copy_real_writes hec
  have hCall := execute_call k 5 6 copyWordsProgram (by decide) rfl
    ready final rfl tc hec hhc
  have hExec : execute (arrayProgram k) (copyAssignments.length+1+(tc+1)) s=
      some (callResult k 5 6 final) := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hCall
  refine ⟨copyAssignments.length+1+(tc+1),callResult k 5 6 final,hExec,rfl,?_,?_,?_,?_,?_,?_⟩
  · simp only [copyAssignments,List.length_cons,List.length_nil] at *
    omega
  · apply cached_transfer E N m cb ob nb B j s _ hc
    intro i hi
    exact (hIdx i (by omega)).trans (hReadyHigh i hi)
  · apply copied_row_values s.memory final.memory s.memory (s.indices 2636) ob j m p
    · intro z hz
      exact (hCopy z hz).trans (congrFun hReadyMem (s.indices 2636+z))
    · exact hValues
  · intro z hz
    exact (hMem z hz).trans (congrFun hReadyMem z)
  · intro i hi
    exact (hIdx i (by omega)).trans (hReadyHigh i (by omega))
  · intro i hi
    exact (hReals i hi).trans (congrFun hReadyReals i)

end NLAFFTClientPolynomialArrayEvaluationCopy
