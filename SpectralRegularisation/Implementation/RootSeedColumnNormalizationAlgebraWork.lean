module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationDataWork

@[expose] public section

/-! Algebra and Euclidean word views for separate positive column scalings.
The inverse pair forces every source column nonzero. All length facts reuse
the checked vector value/norm and actual normalization interfaces. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationAlgebra
open DeterministicSpectralRegularisation Matrix NLAPolynomialDegree
  NLAMatrixMemoryRefinement NLARootSeedPhysicalGramVector NLAVectorProjectionEuclidean
  NLARootSeedColumnNormalization

theorem source_column_nonzero (initial : MachineState)
    (hYX : sourceY initial*sourceX initial=1) (j : Fin (initial.indices 0)) :
    matrixColumn (initial.indices 0) (initial.indices 91084) initial.memory j  ≠  0 := by
  intro hz
  rw [NLASeedEigenvectorGramBridge.matrixColumn_eq_readMatrix] at hz
  have hx (i : Fin (initial.indices 0)) : sourceX initial i j=0 := by
    have hi:=congrArg (fun v : EuclideanSpace ℂ (Fin (initial.indices 0)) => v i) hz
    exact hi
  have hd:=congrArg (fun M : Matrix (Fin (initial.indices 0)) (Fin (initial.indices 0)) ℂ => M j j) hYX
  have hbad : (0:ℂ)=1 := by simpa [Matrix.mul_apply,hx] using hd
  exact zero_ne_one hbad

theorem row_word (n base j i : ℕ) (memory : ℕ → ℝ) :
    readComplex memory (base+2*n*j) i=readComplex memory base (j*n+i) := by
  apply Complex.ext <;> simp only [readComplex] <;> congr 1 <;> ring

theorem transposed_rows (n source destination : ℕ) (a b : ℕ → ℝ)
    (h : ∀ c,c < n → ∀ i,i < n →
      NLAToomStridedGather.complexWord b destination (n*c+i)=
        NLAToomStridedGather.complexWord a source (n*i+c)) (j : Fin n) :
    outputColumn n destination b j=matrixColumn n source a j := by
  apply PiLp.ext
  intro i
  have hw : readComplex b (destination+2*n*j.val) i.val=
      readComplex a source (i.val*n+j.val) := by
    rw [row_word]
    simpa only [NLAToomStridedGather.complexWord,readComplex,Nat.mul_comm] using
      h j.val j.is_lt i.val i.is_lt
  simpa [outputColumn,vector,matrixColumn] using hw

theorem transposed_source_positive (initial : MachineState) (destination : ℕ)
    (memory : ℕ → ℝ) (hYX : sourceY initial*sourceX initial=1)
    (h : ∀ c,c < initial.indices 0 → ∀ i,i < initial.indices 0 →
      NLAToomStridedGather.complexWord memory destination (initial.indices 0*c+i)=
        NLAToomStridedGather.complexWord initial.memory (initial.indices 91084) (initial.indices 0*i+c)) :
    ∀ j,j < initial.indices 0 →
      0 < NLAVectorSquaredSumProgram.value (initial.indices 0) 1
        (destination+2*initial.indices 0*j) memory := by
  intro j hj
  rw [value_norm]
  change 0<‖outputColumn (initial.indices 0) destination memory ⟨j,hj⟩‖^2
  rw [transposed_rows _ _ _ _ _ h]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (source_column_nonzero initial hYX ⟨j,hj⟩))

theorem reciprocal_division (z : ℂ) (a : ℝ) :
    z/(((a⁻¹:ℝ)):ℂ)=(a:ℂ)*z := by
  simp [Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

theorem diagonal_inverse_pair {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i,0 < c i) :
    diagonal (fun i => ((c i:ℝ):ℂ))*diagonal (fun i => (((c i)⁻¹:ℝ):ℂ))=1 ∧
    diagonal (fun i => (((c i)⁻¹:ℝ):ℂ))*diagonal (fun i => ((c i:ℝ):ℂ))=1 := by
  have hC (i : Fin n) : (c i:ℂ)  ≠  0 := by exact_mod_cast (hc i).ne'
  constructor <;> rw [Matrix.diagonal_mul_diagonal] <;> ext i j <;> by_cases hij : i=j
  all_goals first
    | subst j
      simp [Matrix.diagonal,Complex.ofReal_inv,hC]
    | simp [Matrix.diagonal,hij]

theorem inverse_pair_rescaled {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ)
    (c : Fin n → ℝ) (hc : ∀ i,0 < c i) (hYX : Y*X=1) (hXY : X*Y=1) :
    (diagonal (fun i => ((c i:ℝ):ℂ))*Y)*(X*diagonal (fun i => (((c i)⁻¹:ℝ):ℂ)))=1 ∧
    (X*diagonal (fun i => (((c i)⁻¹:ℝ):ℂ)))*(diagonal (fun i => ((c i:ℝ):ℂ))*Y)=1 := by
  have hd:=diagonal_inverse_pair c hc
  constructor
  · calc
      (diagonal (fun i => ((c i:ℝ):ℂ))*Y)*(X*diagonal (fun i => (((c i)⁻¹:ℝ):ℂ)))=
          diagonal (fun i => ((c i:ℝ):ℂ))*(Y*X)*diagonal (fun i => (((c i)⁻¹:ℝ):ℂ)) := by
            simp only [Matrix.mul_assoc]
      _=1 := by rw [hYX,mul_one,hd.1]
  · calc
      (X*diagonal (fun i => (((c i)⁻¹:ℝ):ℂ)))*(diagonal (fun i => ((c i:ℝ):ℂ))*Y)=
          X*(diagonal (fun i => (((c i)⁻¹:ℝ):ℂ))*diagonal (fun i => ((c i:ℝ):ℂ)))*Y := by
            simp only [Matrix.mul_assoc]
      _=1 := by rw [hd.2,mul_one,hXY]

theorem diagonalization_rescaled {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ)
    (values : Fin n → ℂ) (c : Fin n → ℝ) (hc : ∀ i,0 < c i) :
    (X*diagonal (fun i => (((c i)⁻¹:ℝ):ℂ)))*diagonal values*
        (diagonal (fun i => ((c i:ℝ):ℂ))*Y)=X*diagonal values*Y := by
  have hC (i : Fin n) : (c i:ℂ)  ≠  0 := by exact_mod_cast (hc i).ne'
  have hd : diagonal (fun i => (((c i)⁻¹:ℝ):ℂ))*diagonal values*
      diagonal (fun i => ((c i:ℝ):ℂ))=diagonal values := by
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [Complex.ofReal_inv,mul_assoc,mul_left_comm,mul_comm,hC]
  calc
    (X*diagonal (fun i => (((c i)⁻¹:ℝ):ℂ)))*diagonal values*
        (diagonal (fun i => ((c i:ℝ):ℂ))*Y)=
      X*(diagonal (fun i => (((c i)⁻¹:ℝ):ℂ))*diagonal values*
        diagonal (fun i => ((c i:ℝ):ℂ)))*Y := by simp only [Matrix.mul_assoc]
    _=X*diagonal values*Y := by rw [hd]

end NLARootSeedColumnNormalizationAlgebra
end
