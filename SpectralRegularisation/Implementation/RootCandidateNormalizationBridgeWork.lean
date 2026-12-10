module

public import SpectralRegularisation.Implementation.RootInitialCandidateGuardsWork
public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationAllocatedRowsWork

@[expose] public section

/-! Reuse the executed all-row normalization loop without assuming an
inverse for its input vectors. Physical nonzero source columns supply its
division guards. Its stored factors and actual output window produce the
source's norm-estimate choices. This is an internal normalization bridge;
it does not compute an inverse or claim the full adoption runtime. -/
noncomputable section
set_option autoImplicit false
namespace NLARootCandidateNormalizationBridge
open DeterministicSpectralRegularisation Matrix WithLp
  NLAResolventTrueVectors NLAResolventVectorAccuracy
  NLASourceDiagonalisationAccuracy NLAMatrixVectorNormBridge
  NLARootSeedPhysicalGramVector NLAVectorProjectionEuclidean
open scoped Matrix.Norms.L2Operator

theorem source_row_positive {n source : ℕ} (initial : MachineState)
    (D : SourceData n 1 1) (z : Fin n → ℂ)
    (hWords : ∀ j i : Fin n,
      NLAPolynomialDegree.readComplex initial.memory (source+2*n*j.val) i.val=
        sourceRight D (z j) 0 i 0)
    (hNonzero : ∀ j : Fin n,sourceRight D (z j) 0≠0) :
    ∀ j,j<n → 0<NLAVectorSquaredSumProgram.value n 1 (source+2*n*j) initial.memory := by
  intro j hj
  rw [value_norm]
  change 0<‖outputColumn n source initial.memory ⟨j,hj⟩‖^2
  have hv : outputColumn n source initial.memory ⟨j,hj⟩=
      toLp 2 (fun i : Fin n=>sourceRight D (z ⟨j,hj⟩) 0 i 0) := by
    apply PiLp.ext
    intro i
    simpa [outputColumn,vector] using hWords ⟨j,hj⟩ i
  rw [hv,←column_operator_norm_eq_euclidean]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hNonzero ⟨j,hj⟩))

theorem row_scale_comparison {n source output dual factors : ℕ}
    {initial final : MachineState} (D : SourceData n 1 1) (z : Fin n → ℂ)
    (hWords : ∀ j i : Fin n,
      NLAPolynomialDegree.readComplex initial.memory (source+2*n*j.val) i.val=
        sourceRight D (z j) 0 i 0)
    (h : NLARootSeedColumnNormalizationLoop.Result n source output dual factors initial final)
    (j : Fin n) :
    ‖sourceRight D (z j) 0‖ ≤ final.memory (factors+2*j.val) ∧
      final.memory (factors+2*j.val) ≤ (9/8:ℝ)*‖sourceRight D (z j) 0‖ := by
  let tau : ℝ := final.memory (factors+2*j.val)
  have ht : 0<tau := h.factor_positive j.val j.isLt
  have hc : (tau:ℂ)≠0 := by exact_mod_cast ht.ne'
  have hv : toLp 2 (fun i : Fin n=>sourceRight D (z j) 0 i 0)=
      (tau:ℂ) • outputColumn n output final.memory j := by
    apply PiLp.ext
    intro i
    have hw:=h.right_words j.val j.isLt i.val i.isLt
    rw [hWords j i] at hw
    have hEntry : sourceRight D (z j) 0 i 0=
        (tau:ℂ)*NLAPolynomialDegree.readComplex final.memory (output+2*n*j.val) i.val := by
      rw [hw]
      change _=(tau:ℂ)*(_/(tau:ℂ))
      field_simp [hc]
    simpa [outputColumn,vector,smul_eq_mul] using hEntry
  have hn : ‖sourceRight D (z j) 0‖=tau*‖outputColumn n output final.memory j‖ := by
    rw [column_operator_norm_eq_euclidean,hv,norm_smul]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have hw:=h.norm_window j.val j.isLt
  rw [NLARootSeedColumnNormalizationAllocatedRows.sqrt_value_column] at hw
  have hu:=mul_le_mul_of_nonneg_left hw.2 ht.le
  have hl:=mul_le_mul_of_nonneg_left hw.1 ht.le
  change ‖sourceRight D (z j) 0‖ ≤ tau ∧ tau ≤ (9/8:ℝ)*‖sourceRight D (z j) 0‖
  constructor <;> nlinarith only [hn,hu,hl]

theorem choices_of_rows {n source output dual factors : ℕ}
    {initial final : MachineState} (D : SourceData n 1 1) (z : Fin n → ℂ)
    (hWords : ∀ j i : Fin n,
      NLAPolynomialDegree.readComplex initial.memory (source+2*n*j.val) i.val=
        sourceRight D (z j) 0 i 0)
    (h : NLARootSeedColumnNormalizationLoop.Result n source output dual factors initial final) :
    ∃ C : Choices D z,
      C.estimate=(fun j=>final.memory (factors+2*j.val)) ∧
      (∀ i j : Fin n,
        NLAPolynomialDegree.readComplex final.memory (output+2*n*j.val) i.val=candidateBasis C i j) := by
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
    estimate:=fun j=>final.memory (factors+2*j.val)
    estimateLower:=fun j=>(row_scale_comparison D z hWords h j).1
    estimateUpper:=fun j=>(row_scale_comparison D z hWords h j).2 }
  refine ⟨C,rfl,?_⟩
  intro i j
  change NLAPolynomialDegree.readComplex final.memory (output+2*n*j.val) i.val=
    sourceRight D (z j) 0 i 0/((final.memory (factors+2*j.val):ℝ):ℂ)
  rw [h.right_words j.val j.isLt i.val i.isLt,hWords j i]

theorem normalization_choices_from_inputs {n source output dual factors : ℕ}
    (initial : MachineState) (hp : initial.pc=0)
    (hn : initial.indices 103020=n) (hs : initial.indices 103021=source)
    (ho : initial.indices 103022=output) (hd : initial.indices 103023=dual)
    (hf : initial.indices 103024=factors)
    (hSource : source+2*(n*n) ≤ output)
    (hOD : output+2*(n*n) ≤ dual) (hDF : dual+2*(n*n) ≤ factors)
    (D : SourceData n 1 1) (z : Fin n → ℂ)
    (hWords : ∀ j i : Fin n,
      NLAPolynomialDegree.readComplex initial.memory (source+2*n*j.val) i.val=
        sourceRight D (z j) 0 i 0)
    (hNonzero : ∀ j : Fin n,sourceRight D (z j) 0≠0) :
    ∃ (ticks : ℕ) (final : MachineState) (C : Choices D z),
      execute NLARootSeedColumnNormalizationProgram.rowsProgram ticks initial=some final ∧
      Halted NLARootSeedColumnNormalizationProgram.rowsProgram final ∧ ticks ≤ 300*(n+1)^2 ∧
      NLARootSeedColumnNormalizationLoop.Result n source output dual factors initial final ∧
      C.estimate=(fun j=>final.memory (factors+2*j.val)) ∧
      (∀ i j : Fin n,
        NLAPolynomialDegree.readComplex final.memory (output+2*n*j.val) i.val=candidateBasis C i j) := by
  obtain ⟨ticks,final,he,hh,hpc,ht,hResult⟩:=
    NLARootSeedColumnNormalizationLoop.rowsProgram_correct n source output dual factors initial hp
      hn hs ho hd hf hSource hOD hDF (source_row_positive initial D z hWords hNonzero)
  obtain ⟨C,hEstimate,hBasis⟩:=choices_of_rows D z hWords hResult
  exact ⟨ticks,final,C,he,hh,ht,hResult,hEstimate,hBasis⟩

end NLARootCandidateNormalizationBridge
end
