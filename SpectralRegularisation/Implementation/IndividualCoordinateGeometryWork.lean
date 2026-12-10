module

public import SpectralRegularisation.Implementation.IndividualCoordinateFloorWork

@[expose] public section

/-! Euclidean error and exact reference-coordinate identities for the
paper's coordinate floor. No matrix entries or directions are supplied
by an existence oracle; all functions are explicit finite formulas. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualCoordinateAdjustment
open DeterministicSpectralRegularisation Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem row_action_norm_le {n : ℕ} (A : CMatrix n) (v : Fin n → ℂ) :
    ‖euclidean (Matrix.vecMul v A)‖ ≤ ‖A‖*‖euclidean v‖ := by
  let row : Matrix (Fin 1) (Fin n) ℂ:=fun _ i=>v i
  calc
    _=‖row*A‖ := (NLAMatrixVectorNormBridge.row_operator_norm_eq_euclidean (row*A)).symm
    _≤‖row‖*‖A‖ := Matrix.l2_opNorm_mul _ _
    _=‖A‖*‖euclidean v‖ := by rw [NLAMatrixVectorNormBridge.row_operator_norm_eq_euclidean];exact mul_comm _ _

theorem floor_error_norm {n : ℕ} (theta : ℝ) (ht : 0 < theta) (a : Fin n → ℂ) :
    ‖euclidean (fun i=>coordinateFloor theta (a i)-a i)‖ ≤ 2*Real.sqrt (n:ℝ)*theta := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    _=∑ i : Fin n,‖coordinateFloor theta (a i)-a i‖^2 := by rw [EuclideanSpace.norm_sq_eq];rfl
    _≤∑ _i : Fin n,(2*theta)^2 := Finset.sum_le_sum (fun i _=>
      pow_le_pow_left₀ (norm_nonneg _) (coordinateFloor_properties theta ht (a i)).2.2.1 2)
    _=(n:ℝ)*(2*theta)^2 := by simp
    _=(2*Real.sqrt (n:ℝ)*theta)^2 := by simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)];ring

theorem scalar_threshold_budget (n : ℕ) (hn : 1 ≤ n) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    2*Real.sqrt (n:ℝ)*(1/(100*(n:ℝ)^3*(1+A+B)))*Real.sqrt A ≤
      1/(100*(n:ℝ)^2*Real.sqrt (n:ℝ)) := by
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hS : 0 < 1+A+B := by positivity
  have hm : 2*Real.sqrt A ≤ 1+A+B := by
    nlinarith only [sq_nonneg (Real.sqrt A-1),Real.sq_sqrt hA,hB]
  have hRatio : 2*Real.sqrt A/(1+A+B) ≤ 1 := (div_le_one hS).2 hm
  calc
    _=(Real.sqrt (n:ℝ)/(100*(n:ℝ)^3))*(2*Real.sqrt A/(1+A+B)) := by
      field_simp [ne_of_gt hnR,ne_of_gt hS] <;> ring
    _≤(Real.sqrt (n:ℝ)/(100*(n:ℝ)^3))*1 :=
      mul_le_mul_of_nonneg_left hRatio (by positivity)
    _=1/(100*(n:ℝ)^2*Real.sqrt (n:ℝ)) := by
      rw [mul_one]
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      calc
        _=100*(n:ℝ)^2*(Real.sqrt (n:ℝ))^2 := by ring
        _=1*(100*(n:ℝ)^3) := by rw [Real.sq_sqrt hnR.le];ring

theorem adjusted_reference_coordinates {n : ℕ} (X Y : CMatrix n)
    (hXY : X*Y=1) (hYX : Y*X=1) (u v : Fin n → ℂ) :
    Y.mulVec (adjustedColumn X Y u)=(fun i=>coordinateFloor (threshold X Y) (Y.mulVec u i)) ∧
      Matrix.vecMul (adjustedRow X Y v) X=(fun i=>coordinateFloor (threshold X Y) (Matrix.vecMul v X i)) := by
  constructor
  · unfold adjustedColumn
    rw [Matrix.mulVec_mulVec,hYX,Matrix.one_mulVec]
  · unfold adjustedRow
    rw [Matrix.vecMul_vecMul,hYX,Matrix.vecMul_one]

theorem adjusted_displacement {n : ℕ} (hn : 1 ≤ n) (X Y : CMatrix n)
    (hXY : X*Y=1) (hYX : Y*X=1) (u v : Fin n → ℂ) :
    ‖euclidean (adjustedColumn X Y u-u)‖ ≤
      1/(100*(n:ℝ)^2*Real.sqrt (n:ℝ)) ∧
    ‖euclidean (adjustedRow X Y v-v)‖ ≤
      1/(100*(n:ℝ)^2*Real.sqrt (n:ℝ)) := by
  let a:=Y.mulVec u
  let b:=Matrix.vecMul v X
  have ht:=threshold_positive hn X Y
  have hColumnDelta : adjustedColumn X Y u-u=
      X.mulVec ((fun i=>coordinateFloor (threshold X Y) (a i))-a) := by
    rw [Matrix.mulVec_sub]
    change X.mulVec (fun i=>coordinateFloor (threshold X Y) (a i))-u=
      X.mulVec (fun i=>coordinateFloor (threshold X Y) (a i))-X.mulVec (Y.mulVec u)
    rw [Matrix.mulVec_mulVec,hXY,Matrix.one_mulVec]
  have hRowDelta : adjustedRow X Y v-v=
      Matrix.vecMul ((fun i=>coordinateFloor (threshold X Y) (b i))-b) Y := by
    rw [Matrix.sub_vecMul]
    change Matrix.vecMul (fun i=>coordinateFloor (threshold X Y) (b i)) Y-v=
      Matrix.vecMul (fun i=>coordinateFloor (threshold X Y) (b i)) Y-Matrix.vecMul (Matrix.vecMul v X) Y
    rw [Matrix.vecMul_vecMul,hXY,Matrix.vecMul_one]
  constructor
  · calc
      _=‖euclidean (X.mulVec ((fun i=>coordinateFloor (threshold X Y) (a i))-a))‖ := by rw [hColumnDelta]
      _≤‖X‖*‖euclidean ((fun i=>coordinateFloor (threshold X Y) (a i))-a)‖ :=
        Matrix.l2_opNorm_mulVec X (euclidean ((fun i=>coordinateFloor (threshold X Y) (a i))-a))
      _≤Real.sqrt (frobeniusSquared X)*(2*Real.sqrt (n:ℝ)*threshold X Y) :=
        mul_le_mul (operatorNorm_le_frobeniusSqrt X) (floor_error_norm (threshold X Y) ht a)
          (norm_nonneg _) (Real.sqrt_nonneg _)
      _=2*Real.sqrt (n:ℝ)*threshold X Y*Real.sqrt (frobeniusSquared X) := by ring
      _≤_ := scalar_threshold_budget n hn (frobeniusSquared X) (frobeniusSquared Y)
        (frobeniusSquared_nonneg X) (frobeniusSquared_nonneg Y)
  · calc
      _=‖euclidean (Matrix.vecMul ((fun i=>coordinateFloor (threshold X Y) (b i))-b) Y)‖ := by rw [hRowDelta]
      _≤‖Y‖*‖euclidean ((fun i=>coordinateFloor (threshold X Y) (b i))-b)‖ :=
        row_action_norm_le Y ((fun i=>coordinateFloor (threshold X Y) (b i))-b)
      _≤Real.sqrt (frobeniusSquared Y)*(2*Real.sqrt (n:ℝ)*threshold X Y) :=
        mul_le_mul (operatorNorm_le_frobeniusSqrt Y) (floor_error_norm (threshold X Y) ht b)
          (norm_nonneg _) (Real.sqrt_nonneg _)
      _=2*Real.sqrt (n:ℝ)*threshold X Y*Real.sqrt (frobeniusSquared Y) := by ring
      _≤_ := by
        simpa only [threshold,add_comm,add_left_comm,add_assoc] using scalar_threshold_budget n hn
          (frobeniusSquared Y) (frobeniusSquared X) (frobeniusSquared_nonneg Y) (frobeniusSquared_nonneg X)

theorem adjusted_norms_and_nonzero {n : ℕ} (hn : 1 ≤ n) (X Y : CMatrix n)
    (hXY : X*Y=1) (hYX : Y*X=1) (u v : Fin n → ℂ)
    (hu : ‖euclidean u‖ ≤ 1/2) (hv : ‖euclidean v‖ ≤ 1/2) :
    ‖euclidean (adjustedColumn X Y u)‖ ≤ 1 ∧
    ‖euclidean (adjustedRow X Y v)‖ ≤ 1 ∧
    (∀ i,Y.mulVec (adjustedColumn X Y u) i≠0) ∧
    (∀ i,Matrix.vecMul (adjustedRow X Y v) X i≠0) := by
  have hDelta:=adjusted_displacement hn X Y hXY hYX u v
  have hnR : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hSqrt : 1 ≤ Real.sqrt (n:ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hnR
  have hDen : (100:ℝ) ≤ 100*(n:ℝ)^2*Real.sqrt (n:ℝ) := by
    have hSq : (1:ℝ) ≤ (n:ℝ)^2 := one_le_pow₀ hnR
    have hm:=mul_le_mul hSq hSqrt (by norm_num : (0:ℝ) ≤ 1) (sq_nonneg (n:ℝ))
    nlinarith only [hm]
  have hBudget : 1/(100*(n:ℝ)^2*Real.sqrt (n:ℝ)) ≤ 1/2 :=
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<100) hDen).trans (by norm_num)
  have huTriangle : ‖euclidean (adjustedColumn X Y u)‖ ≤
      ‖euclidean (adjustedColumn X Y u-u)‖+‖euclidean u‖ := by
    have he : euclidean (adjustedColumn X Y u)=euclidean (adjustedColumn X Y u-u)+euclidean u := by
      ext i;change adjustedColumn X Y u i=(adjustedColumn X Y u i-u i)+u i;ring
    rw [he]
    exact norm_add_le _ _
  have hvTriangle : ‖euclidean (adjustedRow X Y v)‖ ≤
      ‖euclidean (adjustedRow X Y v-v)‖+‖euclidean v‖ := by
    have he : euclidean (adjustedRow X Y v)=euclidean (adjustedRow X Y v-v)+euclidean v := by
      ext i;change adjustedRow X Y v i=(adjustedRow X Y v i-v i)+v i;ring
    rw [he]
    exact norm_add_le _ _
  have hRef:=adjusted_reference_coordinates X Y hXY hYX u v
  refine ⟨by linarith only [huTriangle,hDelta.1,hu,hBudget],by linarith only [hvTriangle,hDelta.2,hv,hBudget],?_,?_⟩
  · intro i
    rw [hRef.1]
    exact (coordinateFloor_properties _ (threshold_positive hn X Y) _).2.1
  · intro i
    rw [hRef.2]
    exact (coordinateFloor_properties _ (threshold_positive hn X Y) _).2.1

end NLAIndividualCoordinateAdjustment
end
