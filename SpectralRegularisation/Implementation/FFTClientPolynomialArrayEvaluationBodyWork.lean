module

/- Attributed source port of PolynomialArrayEvaluationBodyWork; original pinned source SHA256 3c0429253156dc0a3480568f64fb015d8ec83f4b4ad2a3b300f0a343e650ec2b. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayEvaluationCopyWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayEvaluationAdvanceWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayEvaluationInvariantWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialArrayEvaluationBody
open DeterministicSpectralRegularisation
open NLAFFTClientPolynomialArrayEvaluationProgram NLAFFTClientPolynomialArrayEvaluationData
open NLAFFTClientPolynomialArrayEvaluationScalar NLAFFTClientPolynomialArrayEvaluationCopy
open NLAFFTClientPolynomialArrayEvaluationAdvance NLAFFTClientPolynomialArrayEvaluationInvariant

theorem invariant_pc (k E N m cb ob nb B : ℕ) (p : ℕ → Polynomial ℂ)
    (initial s : MachineState) (j pc : ℕ)
    (h : Invariant k E N m cb ob nb B p initial j s) :
    Invariant k E N m cb ob nb B p initial j {s with pc:=pc} := by
  rcases h with ⟨hc,hco,hv,hm,hi,hr⟩
  rcases hc with ⟨he,hn,hc,hcp,hop,hnb,hb,hj,hz,h1,hcn,hom⟩
  exact ⟨⟨he,hn,hc,hcp,hop,hnb,hb,hj,hz,h1,hcn,hom⟩,hco,hv,hm,hi,hr⟩

theorem body_execute (k E N m cb ob nb B j : ℕ) (hk : 32 ≤ k)
    (p : ℕ → Polynomial ℂ) (initial s : MachineState)
    (hInputs : Inputs E N m cb ob nb B p initial)
    (hj : j<E) (hpc : s.pc=address k 2)
    (hInv : Invariant k E N m cb ob nb B p initial j s) :
    ∃ ticks t, execute (arrayProgram k) ticks s=some t ∧
      ticks ≤ NLAFFTClientPolynomialMultipointExecution.multipointClock k N m+19*m+32 ∧
      (arrayProgram k)[t.pc]?=some (.indexAdd 7007 7007 7010 (address k 1)) ∧
      t.indices 7007=j ∧ t.indices 7000=E ∧ t.indices 7010=1 ∧
      Invariant k E N m cb ob nb B p initial (j+1)
        (countedLoopBump t 7007 7010 (address k 1)) := by
  have hCoeffRow := coefficients_row s.memory cb E N j p hInv.coefficients hj
  have hCoeffEnd := row_end_bound cb E N j hj
  have hOutputEnd := row_end_bound ob E m j hj
  have hNodes : nb ≤ B := by have := hInputs.nodesBeforeArena; omega
  have hPreviousEnd : ob+2*j*m ≤ nb := by have := hInputs.outputBeforeNodes; omega
  obtain ⟨te,evaluated,heval,hpcEval,hte,hcEval,hLower,hValues,hMemEval,hIdxEval,hRealEval⟩ :=
    evaluation_execute k E N m cb ob nb B j hk (p j) (hInputs.degrees j hj)
      s hpc hInv.cached (by have := hInputs.coefficientsBeforeNodes; omega)
      hInputs.nodesBeforeArena hCoeffRow
  have hEvaluatedCoefficients : Coefficients evaluated.memory cb E N p := by
    apply coefficients_congr s.memory evaluated.memory cb E N p hInv.coefficients
    intro z hz0 hz1
    apply hMemEval z (Or.inl (by have := hInputs.coefficientsBeforeNodes; omega))
    exact Or.inl (by have := hInputs.coefficientsBeforeNodes; omega)
  have hEvaluatedValues : Values evaluated.memory ob j m p := by
    apply values_congr s.memory evaluated.memory ob j m p hInv.values
    intro z hz0 hz1
    exact hMemEval z (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨tc,copied,hcopy,hpcCopy,htc,hcCopy,hRow,hMemCopy,hIdxCopy,hRealCopy⟩ :=
    copy_execute k E N m cb ob nb B j (p j) evaluated hpcEval hcEval
      (by have := hInputs.outputBeforeNodes; omega) hLower hValues
  have hCopiedCoefficients : Coefficients copied.memory cb E N p := by
    apply coefficients_congr evaluated.memory copied.memory cb E N p hEvaluatedCoefficients
    intro z hz0 hz1
    exact hMemCopy z (input_span_outside_row E N m cb ob j z hj hInputs.buffersSeparate hz0 hz1)
  have hCopiedPrevious : Values copied.memory ob j m p := by
    apply values_congr evaluated.memory copied.memory ob j m p hEvaluatedValues
    intro z hz0 hz1
    exact hMemCopy z (Or.inl hz1)
  have hCopiedValues := values_extend copied.memory ob j m p hCopiedPrevious hRow
  obtain ⟨t,hadvance,hAt,hjFinal,hEFinal,h1Final,hcFinal,hMemAdvance,hRealAdvance,hIdxAdvance⟩ :=
    advance_execute k E N m cb ob nb B j copied hpcCopy hcCopy
  have hExec : execute (arrayProgram k) (te+tc+2) s=some t := by
    rw [execute_add,execute_add,heval,Option.bind_some,hcopy,Option.bind_some]
    exact hadvance
  refine ⟨te+tc+2,t,hExec,by omega,hAt,hjFinal,hEFinal,h1Final,hcFinal,?_,?_,?_,?_,?_⟩
  · change Coefficients t.memory cb E N p
    simpa only [hMemAdvance] using hCopiedCoefficients
  · change Values t.memory ob (j+1) m p
    simpa only [hMemAdvance] using hCopiedValues
  · intro z hzo hzn hza
    change t.memory z=initial.memory z
    have hzCopy : z<ob+2*j*m ∨ ob+2*j*m+2*m ≤ z := by
      rcases hzo with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    exact (congrFun hMemAdvance z).trans
      ((hMemCopy z hzCopy).trans ((hMemEval z hzn hza).trans (hInv.memoryFrame z hzo hzn hza)))
  · intro i hi
    change (Function.update t.indices 7007 (t.indices 7007+t.indices 7010)) i=initial.indices i
    rw [Function.update_of_ne (by omega : i≠7007)]
    exact (hIdxAdvance i hi).trans
      ((hIdxCopy i hi).trans ((hIdxEval i hi).trans (hInv.indexFrame i hi)))
  · intro i hi
    change t.registers i=initial.registers i
    exact ((congrFun hRealAdvance i).trans (hRealCopy i hi)).trans
      ((hRealEval i hi).trans (hInv.realFrame i hi))

end NLAFFTClientPolynomialArrayEvaluationBody
