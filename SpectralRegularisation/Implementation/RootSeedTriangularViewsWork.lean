module

public import SpectralRegularisation.Implementation.RootSeedTriangularProgramWork
public import SpectralRegularisation.Implementation.RootSeedDualRowsMeaningWork

@[expose] public section

/-! Memory views and a transportable certificate for the columns actually
written by GS. Later allocations retain this certificate by preserving
the earlier GS table; no new matrix or normalization oracle is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTriangularViews
open DeterministicSpectralRegularisation Matrix NLAPolynomialDegree
  NLAMatrixMemoryRefinement NLARootSeedPhysicalGramVector
  NLARootSeedGramSchmidt NLARootSeedGramMatrices NLARootSeedDualRowsMeaning
open scoped Matrix.Norms.L2Operator ComplexConjugate

theorem readMatrix_prefix_eq (n base boundary : ℕ) (a b : ℕ → ℝ)
    (hSpan : base+2*(n*n) ≤ boundary) (h : ∀ i,i < boundary → a i=b i) :
    readMatrix a base n=readMatrix b base n := by
  ext i j
  rw [readMatrix_entry,readMatrix_entry]
  have hb := NLARootSeedPhysicalGramControl.matrix_word_in_prefix n base boundary
    i.val j.val hSpan i.is_lt j.is_lt
  simp only [readComplex,h _ (by omega : base+2*(i.val*n+j.val) < boundary),h _ hb]

theorem transpose_words_matrix (n source destination : ℕ) (a b : ℕ → ℝ)
    (h : ∀ c,c<n → ∀ i,i<n →
      NLAToomStridedGather.complexWord b destination (n*c+i)=
        NLAToomStridedGather.complexWord a source (n*i+c)) :
    readMatrix b destination n=columns (outputColumn n source a) := by
  rw [NLARootSeedPhysicalGramTriangular.columns_eq_storedMatrix]
  ext i j
  rw [readMatrix_entry]
  change readComplex b destination (i.val*n+j.val)=readComplex a source (j.val*n+i.val)
  simpa only [NLAToomStridedGather.complexWord,readComplex,Nat.mul_comm] using
    h i.val i.is_lt j.val j.is_lt

structure Basis (n output : ℕ) (f : Fin n → EuclideanSpace ℂ (Fin n))
    (memory : ℕ → ℝ) : Prop where
  basis : ∃ c : Fin n → ℂ,(∀ i,c i ≠ 0) ∧
    ∀ i,outputColumn n output memory i=scaledGram f c i
  squared_window : ∀ i : Fin n,(127/128:ℝ) ≤ ‖outputColumn n output memory i‖^2 ∧
    ‖outputColumn n output memory i‖^2 ≤ 1

theorem basis_of_gs (n source output : ℕ) (initial final : MachineState)
    (h : NLARootSeedPhysicalGramRoot.Result n source output initial final) :
    Basis n output (matrixColumn n source initial.memory) final.memory :=
  ⟨h.basis,h.squared_window⟩

theorem Basis.prefix_transfer {n output boundary : ℕ}
    {f : Fin n → EuclideanSpace ℂ (Fin n)} {a b : ℕ → ℝ} (h : Basis n output f a)
    (hSpan : output+2*(n*n) ≤ boundary) (hm : ∀ i,i < boundary → b i=a i) :
    Basis n output f b := by
  have he : outputColumn n output b=outputColumn n output a := by
    funext i
    exact output_column_prefix_eq n output boundary b a hSpan hm i
  exact ⟨by simpa only [he] using h.basis,by simpa only [he] using h.squared_window⟩

theorem Basis.orthogonal {n output : ℕ} {f : Fin n → EuclideanSpace ℂ (Fin n)}
    {memory : ℕ → ℝ} (h : Basis n output f memory) :
    Pairwise (fun i j => inner ℂ (outputColumn n output memory i)
      (outputColumn n output memory j)=0) := by
  rcases h.basis with ⟨c,hc,he⟩
  intro i j hij
  rw [he i,he j]
  exact scaledGram_orthogonal f c i j hij

theorem Basis.row_positive {n output : ℕ} {f : Fin n → EuclideanSpace ℂ (Fin n)}
    {memory : ℕ → ℝ} (h : Basis n output f memory) :
    ∀ j,j<n → 0 < NLAVectorSquaredSumProgram.value n 1 (output+2*n*j) memory := by
  intro j hj
  rw [row_value_norm n output memory ⟨j,hj⟩]
  have hb := (h.squared_window ⟨j,hj⟩).1
  linarith

theorem Basis.matrix_certificate {n output : ℕ}
    {f : Fin n → EuclideanSpace ℂ (Fin n)} {memory : ℕ → ℝ}
    (h : Basis n output f memory) (H : CMatrix n) :
    dual (outputColumn n output memory)*columns (outputColumn n output memory)=1 ∧
      columns (outputColumn n output memory)*dual (outputColumn n output memory)=1 ∧
      ‖columns (outputColumn n output memory)‖ ≤ 1 ∧
      ‖dual (outputColumn n output memory)‖ ≤ 128/127 ∧
      ‖columns (outputColumn n output memory)‖*‖dual (outputColumn n output memory)‖ ≤ 100/99 ∧
      H=columns (outputColumn n output memory)*conjugated H (outputColumn n output memory)*
        dual (outputColumn n output memory) := by
  let u := outputColumn n output memory
  have ho := h.orthogonal
  have hp : ∀ i,0 < ‖u i‖^2 := fun i => lt_of_lt_of_le (by norm_num) (h.squared_window i).1
  have hi := columns_mul_dual u ho hp
  refine ⟨dual_mul_columns u ho hp,hi,columns_norm_le_one u ho (fun i => (h.squared_window i).2),
    dual_norm_cap u ho h.squared_window,basis_condition_cap u ho h.squared_window,?_⟩
  change H=columns u*(dual u*H*columns u)*dual u
  symm
  calc
    columns u*(dual u*H*columns u)*dual u=(columns u*dual u)*H*(columns u*dual u) := by
      simp only [Matrix.mul_assoc]
    _=H := by rw [hi,one_mul,mul_one]

end NLARootSeedTriangularViews
end
