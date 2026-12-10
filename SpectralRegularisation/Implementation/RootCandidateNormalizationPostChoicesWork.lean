module

public import SpectralRegularisation.Implementation.RootCandidateNormalizationBridgeWork
public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationAllocatedPostWork

@[expose] public section

/-! The actually normalized row-major candidate matrix and physical factor
table determine the source's Choices. No inverse or norm estimate is an
input; the positive scales and column window are conclusions of the
executed normalization prefix. -/
noncomputable section
set_option autoImplicit false
namespace NLARootCandidateNormalizationPostChoices
open DeterministicSpectralRegularisation Matrix WithLp
  NLAResolventTrueVectors NLAResolventVectorAccuracy
  NLASourceDiagonalisationAccuracy NLAMatrixVectorNormBridge
  NLARootSeedPhysicalGramVector NLARootSeedColumnNormalization
open scoped Matrix.Norms.L2Operator

theorem scale_comparison {front : ℕ} {initial final : MachineState}
    (h : NLARootSeedColumnNormalizationAllocatedPost.Result front initial final)
    (D : SourceData (initial.indices 0) 1 1) (z : Fin (initial.indices 0) → ℂ)
    (hWords : ∀ i j : Fin (initial.indices 0),sourceX initial i j=sourceRight D (z j) 0 i 0)
    (j : Fin (initial.indices 0)) :
    ‖sourceRight D (z j) 0‖ ≤ final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j.val) ∧
      final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j.val) ≤
        (9/8:ℝ)*‖sourceRight D (z j) 0‖ := by
  let tau : ℝ := final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j.val)
  have ht : 0<tau := h.factor_positive j
  have hc : (tau:ℂ)≠0 := by exact_mod_cast ht.ne'
  have hColumn : columnMatrix (sourceX initial) j=sourceRight D (z j) 0 := by
    ext i k
    have hk : k=0 := Subsingleton.elim _ _
    subst k
    exact hWords i j
  have hNorm : ‖sourceRight D (z j) 0‖=
      ‖matrixColumn (initial.indices 0) (initial.indices 91084) initial.memory j‖ := by
    rw [←hColumn,column_operator_norm_eq_euclidean,
      NLASeedEigenvectorGramBridge.matrixColumn_eq_readMatrix]
    rfl
  have hScale : matrixColumn (initial.indices 0) (initial.indices 91084) initial.memory j=
      (tau:ℂ) • matrixColumn (initial.indices 0)
        (front+6*(initial.indices 0*initial.indices 0)) final.memory j := by
    rw [NLASeedEigenvectorGramBridge.matrixColumn_eq_readMatrix,
      NLASeedEigenvectorGramBridge.matrixColumn_eq_readMatrix]
    apply PiLp.ext
    intro i
    change sourceX initial i j=(tau:ℂ)*
      NLAMatrixMemoryRefinement.readMatrix final.memory
        (front+6*(initial.indices 0*initial.indices 0)) (initial.indices 0) i j
    rw [h.right_words i j]
    change _=(tau:ℂ)*(_/(tau:ℂ))
    field_simp [hc]
  have hn : ‖sourceRight D (z j) 0‖=tau*‖matrixColumn (initial.indices 0)
      (front+6*(initial.indices 0*initial.indices 0)) final.memory j‖ := by
    rw [hNorm,hScale,norm_smul]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have hw:=h.column_window j
  have hu:=mul_le_mul_of_nonneg_left hw.2 ht.le
  have hl:=mul_le_mul_of_nonneg_left hw.1 ht.le
  change ‖sourceRight D (z j) 0‖ ≤ tau ∧ tau ≤ (9/8:ℝ)*‖sourceRight D (z j) 0‖
  constructor <;> nlinarith only [hn,hu,hl]

theorem choices_of_post {front : ℕ} {initial final : MachineState}
    (h : NLARootSeedColumnNormalizationAllocatedPost.Result front initial final)
    (D : SourceData (initial.indices 0) 1 1) (z : Fin (initial.indices 0) → ℂ)
    (hWords : ∀ i j : Fin (initial.indices 0),sourceX initial i j=sourceRight D (z j) 0 i 0) :
    ∃ C : Choices D z,
      C.estimate=(fun j=>final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j.val)) ∧
      NLAMatrixMemoryRefinement.readMatrix final.memory
        (front+6*(initial.indices 0*initial.indices 0)) (initial.indices 0)=candidateBasis C := by
  let C : Choices D z := {
    rightRow:=fun _=>0
    rightCol:=fun _=>0
    leftRow:=fun _=>0
    leftCol:=fun _=>0
    rightMax:=by
      intro i k l
      have hk : k=0 := Subsingleton.elim _ _
      have hl : l=0 := Subsingleton.elim _ _
      subst k;subst l;exact le_rfl
    leftMax:=by
      intro i k l
      have hk : k=0 := Subsingleton.elim _ _
      have hl : l=0 := Subsingleton.elim _ _
      subst k;subst l;exact le_rfl
    estimate:=fun j=>final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j.val)
    estimateLower:=fun j=>(scale_comparison h D z hWords j).1
    estimateUpper:=fun j=>(scale_comparison h D z hWords j).2 }
  refine ⟨C,rfl,?_⟩
  ext i j
  change NLAMatrixMemoryRefinement.readMatrix final.memory
    (front+6*(initial.indices 0*initial.indices 0)) (initial.indices 0) i j=
      sourceRight D (z j) 0 i 0/
        ((final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j.val):ℝ):ℂ)
  rw [h.right_words i j,hWords i j]

end NLARootCandidateNormalizationPostChoices
end
