module

/- Attributed source port of PolynomialArrayInterpolationInvariantWork; original pinned source SHA256 cf1e57292a9aeaa8e59fe9d3f389ad8e4e3334dd4e9bb5b943cf1698397e2a7d. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayInterpolationControlWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayInterpolationScalarWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialArrayInterpolationInvariant
open DeterministicSpectralRegularisation
open NLAFFTClientPolynomialArrayInterpolationProgram NLAFFTClientPolynomialArrayInterpolationData

def Completed (memory initial : ℕ → ℝ) (source output completed E L : ℕ) : Prop :=
  ∀ row<completed, ∀ i<L, NLAPolynomialDegree.readComplex memory output (row*L+i)=
    (rowInterpolant initial source E L row).coeff i

structure Invariant (k E L source output : ℕ) (initial : MachineState)
    (row : ℕ) (s : MachineState) : Prop where
  cached : Cached E L source output row s
  coefficients : Completed s.memory initial.memory source output row E L
  memoryFrame : ∀ z, (z<output ∨ valuesEnd output E L ≤ z) →
    (z<temporaryValues output E L ∨ endAddress k output E L ≤ z) →
    s.memory z=initial.memory z
  indexFrame : ∀ i, 9760 ≤ i → s.indices i=initial.indices i
  realFrame : ∀ i, 32 ≤ i → s.registers i=initial.registers i

theorem word_bounds (base completed L row i : ℕ) (hr : row<completed) (hi : i<L) :
    base ≤ base+2*(row*L+i) ∧ base+2*(row*L+i)+1<base+2*L*completed := by
  have h := Nat.mul_le_mul_right L (show row+1 ≤ completed by omega)
  constructor
  · omega
  · nlinarith

theorem input_word_before_output (source output E L row point : ℕ)
    (hBefore : valuesEnd source E L ≤ output) (hr : row<E) (hp : point<L) :
    source+2*(point*E+row)+1<output := by
  have h := Nat.mul_le_mul_right E (show point+1 ≤ L by omega)
  dsimp only [valuesEnd] at hBefore
  nlinarith

theorem input_row_preserved (k E L source output row : ℕ) (initial s : MachineState)
    (hBefore : valuesEnd source E L ≤ output) (hr : row<E)
    (hInv : Invariant k E L source output initial row s) :
    ∀ point<L, rowValues s.memory source E row point=rowValues initial.memory source E row point := by
  intro point hp
  have hb := input_word_before_output source output E L row point hBefore hr hp
  have hTmp : output ≤ temporaryValues output E L := by
    dsimp only [temporaryValues,valuesEnd]
    omega
  apply Complex.ext <;> simp only [rowValues,NLAPolynomialDegree.readComplex]
  · exact hInv.memoryFrame _ (Or.inl (by omega)) (Or.inl (by omega))
  · exact hInv.memoryFrame _ (Or.inl hb) (Or.inl (by omega))

theorem completed_congr (before after initial : ℕ → ℝ) (source output completed E L : ℕ)
    (h : Completed before initial source output completed E L)
    (hm : ∀ z, output ≤ z → z<output+2*L*completed → after z=before z) :
    Completed after initial source output completed E L := by
  intro row hr i hi
  rw [←h row hr i hi]
  have hb := word_bounds output completed L row i hr hi
  apply Complex.ext <;> simp only [NLAPolynomialDegree.readComplex]
  · exact hm _ hb.1 (by omega)
  · exact hm _ (by omega) hb.2

theorem completed_extend (memory initial : ℕ → ℝ) (source output row E L : ℕ)
    (h : Completed memory initial source output row E L)
    (hRow : ∀ i<L, NLAPolynomialDegree.readComplex memory output (row*L+i)=
      (rowInterpolant initial source E L row).coeff i) :
    Completed memory initial source output (row+1) E L := by
  intro j hj i hi
  by_cases hlt : j<row
  · exact h j hlt i hi
  · have heq : j=row := by omega
    subst j
    exact hRow i hi

theorem invariant_pc (k E L source output row pc : ℕ) (initial s : MachineState)
    (h : Invariant k E L source output initial row s) :
    Invariant k E L source output initial row {s with pc:=pc} := by
  rcases h with ⟨hc,hco,hm,hi,hr⟩
  rcases hc with ⟨he,hl,ht,hn,ha,hj,hs,ho,h0,h1,h2,hst⟩
  exact ⟨⟨he,hl,ht,hn,ha,hj,hs,ho,h0,h1,h2,hst⟩,hco,hm,hi,hr⟩

theorem setup_invariant (k E L source output : ℕ) (s : MachineState)
    (hpc : s.pc=address k 0) (hE : s.indices 0=E) (hL : s.indices 1=L)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) :
    ∃ t, execute (arrayProgram k) 18 s=some t ∧ t.pc=address k 1 ∧
      Invariant k E L source output s 0 t := by
  obtain ⟨t,he,hpc,hc,hm,hr,hi⟩ :=
    NLAFFTClientPolynomialArrayInterpolationControl.setup_execute_cached k E L source output s hpc hE hL hSource hOutput
  refine ⟨t,he,hpc,hc,?_,?_,hi,?_⟩
  · intro row hrow
    omega
  · intro z hzo hzt
    exact congrFun hm z
  · intro i h
    exact congrFun hr i

end NLAFFTClientPolynomialArrayInterpolationInvariant
