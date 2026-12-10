module

public import SpectralRegularisation.Implementation.RootGeneralCandidateSelectedWork
public import SpectralRegularisation.Implementation.RootCandidateNormalizationPostChoicesWork

@[expose] public section

/-! General-rank form of the original column-scale comparison. All matrix
columns and stored positive factors come from the same executed normalization. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralCandidate
open DeterministicSpectralRegularisation Matrix WithLp
  NLAResolventTrueVectors NLAResolventVectorAccuracy
  NLASourceDiagonalisationAccuracy NLAMatrixVectorNormBridge
  NLARootSeedPhysicalGramVector NLARootSeedColumnNormalization
open scoped Matrix.Norms.L2Operator

structure SameSelection {n r s : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    (C : Choices D z) (pick : Selected D z) : Prop where
  rr : C.rightRow=pick.rr
  rc : C.rightCol=pick.rc
  lr : C.leftRow=pick.lr
  lc : C.leftCol=pick.lc

theorem selected_scale_comparison {r s front : ℕ} {initial final : MachineState}
    (h : NLARootSeedColumnNormalizationAllocatedPost.Result front initial final)
    (D : SourceData (initial.indices 0) r s) (z : Fin (initial.indices 0) → ℂ) (pick : Selected D z)
    (hWords : ∀ i j : Fin (initial.indices 0),sourceX initial i j=sourceRight D (z j) (pick.rc j) i 0)
    (j : Fin (initial.indices 0)) :
    ‖sourceRight D (z j) (pick.rc j)‖ ≤ final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j.val) ∧
      final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j.val) ≤
        (9/8:ℝ)*‖sourceRight D (z j) (pick.rc j)‖ := by
  let tau : ℝ := final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j.val)
  have ht : 0<tau := h.factor_positive j
  have hc : (tau:ℂ)≠0 := by exact_mod_cast ht.ne'
  have hColumn : columnMatrix (sourceX initial) j=sourceRight D (z j) (pick.rc j) := by
    ext i k
    have hk : k=0 := Subsingleton.elim _ _
    subst k
    exact hWords i j
  have hNorm : ‖sourceRight D (z j) (pick.rc j)‖=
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
  have hn : ‖sourceRight D (z j) (pick.rc j)‖=tau*‖matrixColumn (initial.indices 0)
      (front+6*(initial.indices 0*initial.indices 0)) final.memory j‖ := by
    rw [hNorm,hScale,norm_smul]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have hw:=h.column_window j
  have hu:=mul_le_mul_of_nonneg_left hw.2 ht.le
  have hl:=mul_le_mul_of_nonneg_left hw.1 ht.le
  change ‖sourceRight D (z j) (pick.rc j)‖ ≤ tau ∧ tau ≤ (9/8:ℝ)*‖sourceRight D (z j) (pick.rc j)‖
  constructor <;> nlinarith only [hn,hu,hl]

theorem selected_choices_of_post {r s front : ℕ} {initial final : MachineState}
    (h : NLARootSeedColumnNormalizationAllocatedPost.Result front initial final)
    (D : SourceData (initial.indices 0) r s) (z : Fin (initial.indices 0) → ℂ) (pick : Selected D z)
    (hWords : ∀ i j : Fin (initial.indices 0),sourceX initial i j=sourceRight D (z j) (pick.rc j) i 0) :
    ∃ C : Choices D z, SameSelection C pick ∧
      C.estimate=(fun j=>final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j.val)) ∧
      NLAMatrixMemoryRefinement.readMatrix final.memory
        (front+6*(initial.indices 0*initial.indices 0)) (initial.indices 0)=candidateBasis C := by
  let C : Choices D z := {
    rightRow:=pick.rr
    rightCol:=pick.rc
    leftRow:=pick.lr
    leftCol:=pick.lc
    rightMax:=pick.rightMax
    leftMax:=pick.leftMax
    estimate:=fun j=>final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j.val)
    estimateLower:=fun j=>(selected_scale_comparison h D z pick hWords j).1
    estimateUpper:=fun j=>(selected_scale_comparison h D z pick hWords j).2 }
  refine ⟨C,⟨rfl,rfl,rfl,rfl⟩,rfl,?_⟩
  ext i j
  change NLAMatrixMemoryRefinement.readMatrix final.memory
    (front+6*(initial.indices 0*initial.indices 0)) (initial.indices 0) i j=
      sourceRight D (z j) (pick.rc j) i 0/
        ((final.memory (front+8*(initial.indices 0*initial.indices 0)+2*j.val):ℝ):ℂ)
  rw [h.right_words i j,hWords i j]

end NLARootGeneralCandidate
end
