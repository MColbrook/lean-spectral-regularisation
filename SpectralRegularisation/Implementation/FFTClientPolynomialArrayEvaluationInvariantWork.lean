module

/- Attributed source port of PolynomialArrayEvaluationInvariantWork; original pinned source SHA256 4268798d9983a73231eeab57bc8423969cca0f97507d8832de4a7dbd41e5da74. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayEvaluationDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialArrayEvaluationInvariant
open DeterministicSpectralRegularisation
open NLAFFTClientPolynomialArrayEvaluationProgram NLAFFTClientPolynomialArrayEvaluationData

structure Inputs (E N m cb ob nb B : ℕ) (p : ℕ → Polynomial ℂ)
    (initial : MachineState) : Prop where
  degrees : ∀ j < E, (p j).degree<(N : WithBot ℕ)
  coefficients : Coefficients initial.memory cb E N p
  coefficientsBeforeNodes : cb+2*E*N ≤ nb
  outputBeforeNodes : ob+2*E*m ≤ nb
  buffersSeparate : cb+2*E*N ≤ ob ∨ ob+2*E*m ≤ cb
  nodesBeforeArena : nb+2*m ≤ B

structure Invariant (k E N m cb ob nb B : ℕ) (p : ℕ → Polynomial ℂ)
    (initial : MachineState) (j : ℕ) (s : MachineState) : Prop where
  cached : Cached E N m cb ob nb B j s
  coefficients : Coefficients s.memory cb E N p
  values : Values s.memory ob j m p
  memoryFrame : ∀ z, (z<ob ∨ ob+2*E*m ≤ z) →
    (z<nb ∨ nb+2*m ≤ z) →
    (z<B ∨ NLAFFTClientIntegerNodeMultipoint.endAddress k N m B ≤ z) →
    s.memory z=initial.memory z
  indexFrame : ∀ i, 7020 ≤ i → s.indices i=initial.indices i
  realFrame : ∀ i, 32 ≤ i → s.registers i=initial.registers i

theorem row_word_bounds (base E N j i : ℕ) (hj : j<E) (hi : i<N) :
    base ≤ base+2*(j*N+i) ∧ base+2*(j*N+i)+1<base+2*E*N := by
  have h := Nat.mul_le_mul_right N (show j+1 ≤ E by omega)
  constructor
  · omega
  · nlinarith

theorem row_end_bound (base E N j : ℕ) (hj : j<E) :
    base+2*j*N+2*N ≤ base+2*E*N := by
  have h := Nat.mul_le_mul_right N (show j+1 ≤ E by omega)
  nlinarith

theorem coefficients_congr (source target : ℕ → ℝ) (cb E N : ℕ)
    (p : ℕ → Polynomial ℂ) (hc : Coefficients source cb E N p)
    (hSame : ∀ z, cb ≤ z → z<cb+2*E*N → target z=source z) :
    Coefficients target cb E N p := by
  intro j hj i hi
  rw [←hc j hj i hi]
  have h := row_word_bounds cb E N j i hj hi
  apply Complex.ext <;> simp only [NLAPolynomialDegree.readComplex]
  · exact hSame _ h.1 (by omega)
  · exact hSame _ (by omega) h.2

theorem values_congr (source target : ℕ → ℝ) (ob completed m : ℕ)
    (p : ℕ → Polynomial ℂ) (hv : Values source ob completed m p)
    (hSame : ∀ z, ob ≤ z → z<ob+2*completed*m → target z=source z) :
    Values target ob completed m p := by
  intro j hj i hi
  rw [←hv j hj i hi]
  have h := row_word_bounds ob completed m j i hj hi
  apply Complex.ext <;> simp only [NLAPolynomialDegree.readComplex]
  · exact hSame _ h.1 (by omega)
  · exact hSame _ (by omega) h.2

theorem values_extend (memory : ℕ → ℝ) (ob j m : ℕ) (p : ℕ → Polynomial ℂ)
    (hv : Values memory ob j m p)
    (hRow : ∀ i < m,
      NLAPolynomialDegree.readComplex memory ob (j*m+i)=(p j).eval (i:ℂ)) :
    Values memory ob (j+1) m p := by
  intro row hrow i hi
  by_cases h : row<j
  · exact hv row h i hi
  · have heq : row=j := by omega
    subst row
    exact hRow i hi

theorem input_span_outside_row (E N m cb ob j z : ℕ) (hj : j<E)
    (hSeparate : cb+2*E*N ≤ ob ∨ ob+2*E*m ≤ cb)
    (hz0 : cb ≤ z) (hz1 : z<cb+2*E*N) :
    z<ob+2*j*m ∨ ob+2*j*m+2*m ≤ z := by
  rcases hSeparate with h|h
  · left
    omega
  · right
    have hb := row_end_bound ob E m j hj
    omega

theorem setup_invariant (k E N m cb ob nb B : ℕ) (p : ℕ → Polynomial ℂ)
    (s : MachineState) (hInputs : Inputs E N m cb ob nb B p s)
    (hpc : s.pc=address k 0) (hE : s.indices 0=E) (hN : s.indices 1=N)
    (hm : s.indices 2=m) (hcb : s.indices 15=cb) (hob : s.indices 16=ob)
    (hnb : s.indices 18=nb) (hB : s.indices 17=B) :
    ∃ t, execute (arrayProgram k) 13 s=some t ∧ t.pc=address k 1 ∧
      Invariant k E N m cb ob nb B p s 0 t := by
  obtain ⟨t,he,hpc,hc,hmem,hr,hi⟩ :=
    setup_execute_cached k E N m cb ob nb B s hpc hE hN hm hcb hob hnb hB
  refine ⟨t,he,hpc,hc,?_,?_,?_,hi,?_⟩
  · simpa only [hmem] using hInputs.coefficients
  · intro j hj
    omega
  · intro z hzo hzn hza
    exact congrFun hmem z
  · intro i h
    exact congrFun hr i

end NLAFFTClientPolynomialArrayEvaluationInvariant
