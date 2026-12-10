module

public import SpectralRegularisation.Implementation.RootSeedPhysicalGramRootWork
public import SpectralRegularisation.Implementation.RootSeedGramTriangularWork

@[expose] public section

/-! Transfer of the actual physical GS output to the previously checked
triangularization and Euclidean condition certificate. The eigenvector
equations for the actual input matrix columns remain explicit here.
The old matrix-algebra proofs receive zero repeated proof credit. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPhysicalGramTriangular
open DeterministicSpectralRegularisation Matrix NLAPolynomialDegree
  NLARootSeedPhysicalGramVector NLARootSeedGramSchmidt NLARootSeedGramMatrices
open scoped Matrix.Norms.L2Operator

def storedMatrix (n output : ℕ) (memory : ℕ → ℝ) : CMatrix n :=
  fun i j => readComplex memory output (j.val*n+i.val)

theorem columns_eq_storedMatrix (n output : ℕ) (memory : ℕ → ℝ) :
    columns (outputColumn n output memory) = storedMatrix n output memory := by
  ext i j
  simp [columns,outputColumn,NLAVectorProjectionEuclidean.vector,storedMatrix,readComplex,
    Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc]

theorem actual_basis_certificate (n source output : ℕ) (initial final : MachineState)
    (h : NLARootSeedPhysicalGramRoot.Result n source output initial final)
    (H : CMatrix n) (nodes : Fin n → ℂ)
    (hf : LinearIndependent ℂ (matrixColumn n source initial.memory))
    (he : ∀ i,Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) H
      (matrixColumn n source initial.memory i)=nodes i • matrixColumn n source initial.memory i) :
    dual (outputColumn n output final.memory)*storedMatrix n output final.memory=1 ∧
      storedMatrix n output final.memory*dual (outputColumn n output final.memory)=1 ∧
      ‖storedMatrix n output final.memory‖ ≤ 1 ∧
      ‖dual (outputColumn n output final.memory)‖ ≤ 128/127 ∧
      ‖storedMatrix n output final.memory‖*‖dual (outputColumn n output final.memory)‖ ≤ 100/99 ∧
      Matrix.IsUpperTriangular (conjugated H (outputColumn n output final.memory)) ∧
      (∀ i,conjugated H (outputColumn n output final.memory) i i=nodes i) ∧
      H=storedMatrix n output final.memory*conjugated H (outputColumn n output final.memory)*
        dual (outputColumn n output final.memory) ∧
      ‖conjugated H (outputColumn n output final.memory)‖ ≤ (100/99)*‖H‖ := by
  rcases h.basis with ⟨c,hc,hColumns⟩
  have hu : outputColumn n output final.memory = scaledGram (matrixColumn n source initial.memory) c :=
    funext hColumns
  have hd : ∀ i,(127/128:ℝ) ≤ ‖scaledGram (matrixColumn n source initial.memory) c i‖^2 ∧
      ‖scaledGram (matrixColumn n source initial.memory) c i‖^2 ≤ 1 := by
    intro i
    simpa only [hColumns i] using h.squared_window i
  have hCert := NLARootSeedGramTriangular.scaledGram_basis_certificate H
    (matrixColumn n source initial.memory) nodes c he hf hc hd
  have hOrth : Pairwise (fun i j => inner ℂ
      (scaledGram (matrixColumn n source initial.memory) c i)
      (scaledGram (matrixColumn n source initial.memory) c j)=0) :=
    fun _ _ hij => scaledGram_orthogonal _ _ _ _ hij
  have hU := columns_norm_le_one _ hOrth (fun i => (hd i).2)
  have hW := dual_norm_cap _ hOrth hd
  have hT := NLARootSeedGramTriangular.scaledGram_conjugated_norm H
    (matrixColumn n source initial.memory) c hd
  rw [←columns_eq_storedMatrix]
  simp only [hu]
  exact ⟨hCert.1,hCert.2.1,hU,hW,hCert.2.2.1,hCert.2.2.2.1,hCert.2.2.2.2.1,
    hCert.2.2.2.2.2,hT⟩

end NLARootSeedPhysicalGramTriangular
end
