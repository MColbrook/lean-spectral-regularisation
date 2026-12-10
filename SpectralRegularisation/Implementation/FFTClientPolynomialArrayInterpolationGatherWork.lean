module

/- Attributed source port of PolynomialArrayInterpolationGatherWork; original pinned source SHA256 a389a5298abfc784c14e12bc172a9d8849123a4bb401b59a7f7b20af3f00d151. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayInterpolationDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialArrayInterpolationGather
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialArrayInterpolationProgram NLAFFTClientPolynomialArrayInterpolationData

theorem gather_ready (E L source output row : ℕ) (s : MachineState)
    (hc : Cached E L source output row s) :
    let u := run gatherAssignments {s with pc:=0}
    u.indices 0=L ∧ u.indices 16=source+2*row ∧
      u.indices 17=temporaryValues output E L ∧ u.indices 20=E := by
  simp [gatherAssignments,run,applyAssignment,destination,value,
    hc.points,hc.sourceCursor,hc.temporaryValues,hc.entries,hc.zero]

theorem gather_execute (k E L source output row : ℕ) (s : MachineState)
    (hpc : s.pc=address k 2) (hc : Cached E L source output row s) (hr : row<E)
    (hBefore : valuesEnd source E L ≤ output) :
    ∃ ticks t, execute (arrayProgram k) ticks s=some t ∧ t.pc=address k 4 ∧
      ticks ≤ 11*L+14 ∧ Cached E L source output row t ∧
      (∀ i<L, NLAPolynomialDegree.readComplex t.memory (temporaryValues output E L) i=
        rowValues s.memory source E row i) ∧
      (∀ z, z<temporaryValues output E L ∨ temporaryValues output E L+2*L ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 9760 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let u := run gatherAssignments {s with pc:=0}
  let ready := callResult k 2 3 u
  obtain ⟨he,hh,hp⟩ := program_correct gatherAssignments {s with pc:=0} rfl
  have hSetup := execute_call k 2 3 (NLANaturalIndexCode.program gatherAssignments)
    (by decide) rfl s u hpc gatherAssignments.length he hh
  obtain ⟨hCount,hSource,hDestination,hStride⟩ := gather_ready E L source output row s hc
  have hReadyMem : ready.memory=s.memory := run_memory gatherAssignments {s with pc:=0}
  have hReadyReals : ready.registers=s.registers := run_reals gatherAssignments {s with pc:=0}
  have hReadyHigh (i : ℕ) (hi : 9700 ≤ i) : ready.indices i=s.indices i := by
    change (run gatherAssignments {s with pc:=0}).indices i=s.indices i
    apply run_index_outside
    simp only [gatherAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro a ha
    rcases ha with rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega
  obtain ⟨tg,final,heg,hhg,hpg,hWords,hOutside,hCountFinal,hIdx,hReals,htg⟩ :=
    NLAToomStridedGather.gatherProgram_correct L (source+2*row) (temporaryValues output E L) E
      {ready with pc:=0} rfl hCount hSource hDestination hStride (by omega)
      (Or.inr (row_gather_separate E L source output row hr hBefore))
  have hCall := execute_call k 3 4 NLAToomStridedGather.gatherProgram (by decide) rfl
    ready final rfl tg heg hhg
  have hExec : execute (arrayProgram k) (gatherAssignments.length+1+(tg+1)) s=
      some (callResult k 3 4 final) := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hCall
  refine ⟨gatherAssignments.length+1+(tg+1),callResult k 3 4 final,hExec,rfl,?_,?_,?_,?_,?_,?_⟩
  · simp only [gatherAssignments,List.length_cons,List.length_nil]
    omega
  · apply cached_transfer E L source output row s _ hc
    intro i hi
    exact (hIdx i (by omega)).trans (hReadyHigh i hi)
  · intro i hi
    have h := hWords i hi
    change NLAToomStridedGather.complexWord final.memory (temporaryValues output E L) i=
      NLAToomStridedGather.complexWord ready.memory (source+2*row) (E*i) at h
    rw [hReadyMem,gathered_row_word] at h
    simpa only [callResult,jump,relocateState,NLAPolynomialDegree.readComplex,
      NLAToomStridedGather.complexWord] using h
  · intro z hz
    exact (hOutside z hz).trans (congrFun hReadyMem z)
  · intro i hi
    exact (hIdx i (by omega)).trans (hReadyHigh i (by omega))
  · intro i hi
    exact (hReals i (by omega)).trans (congrFun hReadyReals i)

end NLAFFTClientPolynomialArrayInterpolationGather
