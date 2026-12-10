module

/- Attributed source port of PolynomialArrayInterpolationBodyWork; original pinned source SHA256 2c6dd75ef8310e27f24596d49ab98309b720f6a3bb19aeb891d3e51898221e05. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayInterpolationGatherWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayInterpolationCopyWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayInterpolationInvariantWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialArrayInterpolationBody
open DeterministicSpectralRegularisation
open NLAFFTClientPolynomialArrayInterpolationProgram NLAFFTClientPolynomialArrayInterpolationData
open NLAFFTClientPolynomialArrayInterpolationGather NLAFFTClientPolynomialArrayInterpolationScalar
open NLAFFTClientPolynomialArrayInterpolationCopy NLAFFTClientPolynomialArrayInterpolationInvariant

theorem body_execute (k E L source output row : ℕ) (hk : 32 ≤ k)
    (initial s : MachineState) (hBefore : valuesEnd source E L ≤ output)
    (hr : row<E) (hpc : s.pc=address k 2)
    (hInv : Invariant k E L source output initial row s) :
    ∃ ticks t, execute (arrayProgram k) ticks s=some t ∧
      ticks ≤ NLAFFTClientPolynomialInterpolationExecution.interpolationClock k L+30*L+43 ∧
      (arrayProgram k)[t.pc]?=some (.indexAdd 9707 9707 9711 (address k 1)) ∧
      t.indices 9707=row ∧ t.indices 9700=E ∧ t.indices 9711=1 ∧
      Invariant k E L source output initial (row+1)
        (countedLoopBump t 9707 9711 (address k 1)) := by
  have hPrevious : output+2*L*row ≤ temporaryValues output E L := by
    have h := output_row_before_temporary E L output row hr
    omega
  have hTotal : output+2*L*row+2*L ≤ valuesEnd output E L := by
    have h := Nat.mul_le_mul_left (2*L) (show row+1 ≤ E by omega)
    dsimp only [valuesEnd]
    nlinarith
  have hTmpEnd : temporaryValues output E L+2*L ≤ endAddress k output E L := by
    have h := arena_before_endAddress k output E L
    dsimp only [arena,nodeBase] at h
    omega
  obtain ⟨tg,gathered,hg,hpg,htg,hcg,hValues,hmg,hig,hrg⟩ :=
    gather_execute k E L source output row s hpc hInv.cached hr hBefore
  have hValuesInitial : ∀ i<L,
      NLAPolynomialDegree.readComplex gathered.memory (temporaryValues output E L) i=
        rowValues initial.memory source E row i := by
    intro i hi
    exact (hValues i hi).trans (input_row_preserved k E L source output row initial s hBefore hr hInv i hi)
  obtain ⟨ti,interpolated,hinterp,hpi,hti,hci,hLower,hCoeffs,hmi,hii,hri⟩ :=
    interpolation_execute k E L source output row hk
      (rowValues initial.memory source E row) gathered hpg hcg hValuesInitial
  have hGatheredPrevious : Completed gathered.memory initial.memory source output row E L := by
    apply completed_congr s.memory gathered.memory initial.memory source output row E L hInv.coefficients
    intro z hz0 hz1
    exact hmg z (Or.inl (by omega))
  have hInterpolatedPrevious : Completed interpolated.memory initial.memory source output row E L := by
    apply completed_congr gathered.memory interpolated.memory initial.memory source output row E L hGatheredPrevious
    intro z hz0 hz1
    exact hmi z (Or.inl (by omega))
  obtain ⟨tc,copied,hcopy,hpcCopy,htc,hcc,hRow,hmc,hic,hrc⟩ :=
    copy_execute k E L source output row (rowInterpolant initial.memory source E L row)
      interpolated hpi hci hr hLower hCoeffs
  have hCopiedPrevious : Completed copied.memory initial.memory source output row E L := by
    apply completed_congr interpolated.memory copied.memory initial.memory source output row E L hInterpolatedPrevious
    intro z hz0 hz1
    exact hmc z (Or.inl hz1)
  have hCopiedAll := completed_extend copied.memory initial.memory source output row E L hCopiedPrevious hRow
  obtain ⟨t,hadvance,hAt,hRowFinal,hEFinal,h1Final,hcFinal,hmAdvance,hrAdvance,hiAdvance⟩ :=
    NLAFFTClientPolynomialArrayInterpolationControl.advance_execute k E L source output row copied hpcCopy hcc
  have hExec : execute (arrayProgram k) (tg+ti+tc+2) s=some t := by
    rw [execute_add,execute_add,execute_add,hg,Option.bind_some,hinterp,Option.bind_some,hcopy,Option.bind_some]
    exact hadvance
  refine ⟨tg+ti+tc+2,t,hExec,by omega,hAt,hRowFinal,hEFinal,h1Final,hcFinal,?_,?_,?_,?_⟩
  · change Completed t.memory initial.memory source output (row+1) E L
    simpa only [hmAdvance] using hCopiedAll
  · intro z hzo hzt
    change t.memory z=initial.memory z
    have hzCopy : z<output+2*L*row ∨ output+2*L*row+2*L ≤ z := by
      rcases hzo with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hzGather : z<temporaryValues output E L ∨ temporaryValues output E L+2*L ≤ z := by
      rcases hzt with h|h
      · exact Or.inl h
      · exact Or.inr (by omega)
    exact (congrFun hmAdvance z).trans ((hmc z hzCopy).trans
      ((hmi z hzt).trans ((hmg z hzGather).trans (hInv.memoryFrame z hzo hzt))))
  · intro i hi
    change (Function.update t.indices 9707 (t.indices 9707+t.indices 9711)) i=initial.indices i
    rw [Function.update_of_ne (by omega : i≠9707)]
    exact (hiAdvance i hi).trans ((hic i hi).trans ((hii i hi).trans ((hig i hi).trans (hInv.indexFrame i hi))))
  · intro i hi
    change t.registers i=initial.registers i
    exact (congrFun hrAdvance i).trans ((hrc i hi).trans ((hri i hi).trans ((hrg i hi).trans (hInv.realFrame i hi))))

end NLAFFTClientPolynomialArrayInterpolationBody
