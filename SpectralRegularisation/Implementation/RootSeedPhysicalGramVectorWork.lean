module

public import SpectralRegularisation.Implementation.RootSeedPhysicalGramGatherLoopWork
public import SpectralRegularisation.Implementation.VectorProjectionEuclideanWork
public import SpectralRegularisation.Implementation.RootSeedPhysicalGramMathWork

@[expose] public section

/-! Euclidean meaning of actual row-major source columns and contiguous
rows of the transposed GS output. The source words are not assumed given
by a future execution: they are read from the initial machine memory. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPhysicalGramVector
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAVectorProjectionEuclidean NLARootSeedPhysicalGramGatherLoop

def matrixColumn (n source : ℕ) (memory : ℕ → ℝ) (j : Fin n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n => readComplex memory source (i.val*n+j.val))

def outputColumn (n output : ℕ) (memory : ℕ → ℝ) (j : Fin n) : EuclideanSpace ℂ (Fin n) :=
  vector n 1 (output+2*n*j.val) memory

theorem vector_words_eq (n source : ℕ) (a b : ℕ → ℝ)
    (h : ∀ i,i < n → readComplex a source i = readComplex b source i) :
    vector n 1 source a = vector n 1 source b := by
  apply PiLp.ext
  intro i
  simpa [vector] using h i.val i.is_lt

theorem vector_prefix_eq (n source frontier : ℕ) (a b : ℕ → ℝ)
    (hSpan : source+2*n ≤ frontier) (h : ∀ i,i < frontier → a i = b i) :
    vector n 1 source a = vector n 1 source b := by
  apply vector_words_eq
  intro i hi
  simp only [readComplex,h _ (by omega : source+2*i < frontier),
    h _ (by omega : source+2*i+1 < frontier)]

theorem vector_prefix_frame (n source boundary endOfWrite : ℕ) (a b : ℕ → ℝ)
    (hSpan : source+2*n ≤ boundary)
    (h : ∀ i,i < boundary ∨ endOfWrite ≤ i → a i = b i) :
    vector n 1 source a = vector n 1 source b :=
  vector_prefix_eq _ _ _ _ _ hSpan (fun i hi => h i (Or.inl hi))

theorem gathered_reference_vector (n source output reference residual frontier : ℕ)
    (j : Fin n) (initial final : MachineState)
    (h : Result n source output reference residual frontier j.val initial final) :
    vector n 1 reference final.memory = matrixColumn n source initial.memory j := by
  apply PiLp.ext
  intro i
  simpa [vector,matrixColumn] using (gathered_complex_words _ _ _ _ _ _ _ initial final h i.val i.is_lt).1

theorem gathered_residual_vector (n source output reference residual frontier : ℕ)
    (j : Fin n) (initial final : MachineState)
    (h : Result n source output reference residual frontier j.val initial final) :
    vector n 1 residual final.memory = matrixColumn n source initial.memory j := by
  apply PiLp.ext
  intro i
  simpa [vector,matrixColumn] using (gathered_complex_words _ _ _ _ _ _ _ initial final h i.val i.is_lt).2

theorem source_column_prefix_eq (n source boundary : ℕ) (a b : ℕ → ℝ)
    (hSpan : source+2*(n*n) ≤ boundary) (h : ∀ i,i < boundary → a i = b i) (j : Fin n) :
    matrixColumn n source a j = matrixColumn n source b j := by
  apply PiLp.ext
  intro i
  have hb := NLARootSeedPhysicalGramControl.matrix_word_in_prefix n source boundary i.val j.val
    hSpan i.is_lt j.is_lt
  simp [matrixColumn,readComplex,h _ (by omega : source+2*(i.val*n+j.val) < boundary),h _ hb]

theorem output_column_prefix_eq (n output boundary : ℕ) (a b : ℕ → ℝ)
    (hSpan : output+2*(n*n) ≤ boundary) (h : ∀ i,i < boundary → a i = b i) (j : Fin n) :
    outputColumn n output a j = outputColumn n output b j := by
  apply vector_prefix_eq n (output+2*n*j.val) boundary a b
  have hj := NLARootSeedPhysicalGramControl.output_row_before_reference n output j.val j.is_lt
  omega
  exact h

end NLARootSeedPhysicalGramVector
end
