module

public import SpectralRegularisation.Implementation.RootSeedTriangularRootWork

@[expose] public section

/-! Algebraic certificates for the matrices physically written by the
combined constructor. Upper triangularity retains the actual initial F
eigenvector equations; construction itself does not assume those equations. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTriangularCertificate
open DeterministicSpectralRegularisation Matrix NLAMatrixMemoryRefinement
  NLARootSeedPhysicalGramVector NLARootSeedGramMatrices NLARootSeedTriangularRestore
open scoped Matrix.Norms.L2Operator ComplexConjugate

def U (n : ℕ) (s : MachineState) : CMatrix n := readMatrix s.memory (s.indices 91063) n
def W (n : ℕ) (s : MachineState) : CMatrix n := readMatrix s.memory (s.indices 91064) n
def T (n : ℕ) (s : MachineState) : CMatrix n := readMatrix s.memory (s.indices 91065) n

theorem basis_certificate (n source output : ℕ) (initial final : MachineState)
    (h : Result n source output initial final) :
    W n final*U n final=1 ∧ U n final*W n final=1 ∧
      ‖U n final‖ ≤ 1 ∧ ‖W n final‖ ≤ 128/127 ∧
      ‖U n final‖*‖W n final‖ ≤ 100/99 ∧
      readMatrix initial.memory (initial.indices 34) n=U n final*T n final*W n final ∧
      ‖T n final‖ ≤ (100/99)*‖readMatrix initial.memory (initial.indices 34) n‖ := by
  let H := readMatrix initial.memory (initial.indices 34) n
  let u := outputColumn n output final.memory
  have hc := h.basis.matrix_certificate H
  have hNorm : ‖conjugated H u‖ ≤ (100/99)*‖H‖ := by
    calc
      _ ≤ (‖dual u‖*‖H‖)*‖columns u‖ :=
        (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _=(‖columns u‖*‖dual u‖)*‖H‖ := by ring
      _≤(100/99)*‖H‖ := mul_le_mul_of_nonneg_right hc.2.2.2.2.1 (norm_nonneg H)
  simp only [U,W,T,h.unitary,h.dual,h.triangular]
  exact ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2.1,hc.2.2.2.2.2,hNorm⟩

theorem eigenvector_certificate (n source output : ℕ) (initial final : MachineState)
    (h : Result n source output initial final) (nodes : Fin n → ℂ)
    (hf : LinearIndependent ℂ (matrixColumn n source initial.memory))
    (he : ∀ i,Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ)
      (readMatrix initial.memory (initial.indices 34) n) (matrixColumn n source initial.memory i)=
        nodes i • matrixColumn n source initial.memory i) :
    Matrix.IsUpperTriangular (T n final) ∧ ∀ i,T n final i i=nodes i := by
  rcases h.basis.basis with ⟨c,hc,heColumns⟩
  have hu : outputColumn n output final.memory=
      NLARootSeedGramSchmidt.scaledGram (matrixColumn n source initial.memory) c := funext heColumns
  rw [T,h.triangular,hu]
  exact ⟨NLARootSeedGramTriangular.scaledGram_upperTriangular _ _ nodes c he hc,
    NLARootSeedGramTriangular.scaledGram_diagonal _ _ nodes c he hf hc⟩

end NLARootSeedTriangularCertificate
end
