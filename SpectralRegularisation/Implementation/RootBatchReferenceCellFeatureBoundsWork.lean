module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellFeaturesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry

theorem width_antitone:Antitone cellWidth:=by
  intro a b small
  unfold cellWidth
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) small)

theorem bounded_feature_entry {d r:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (h:ℕ) (I:GridKey)
    (a:Fin r) (j:ℕ) (i:Fin d) (bound:‖U i a‖≤2):‖cellFeature x U h I a j i‖≤2:=by
  unfold cellFeature
  split_ifs with key
  · have place:=source_inside_disk (cellWidth h) (x i) (cell_width_positive _)
    rw [key] at place
    have ratio:‖(x i-cellCenter (cellWidth h) I)/(cellWidth h:ℂ)‖≤1:=by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (cell_width_positive _)]
      exact (div_le_one₀ (cell_width_positive _)).mpr place
    rw [norm_mul,norm_pow]
    calc
      _≤‖U i a‖*1:=mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) ratio) (norm_nonneg _)
      _≤2:=by simpa using bound
  · simp

theorem far_coefficient_bound {r n τ h:ℕ} (c:Fin r→ℂ) (z:ℂ) (I:GridKey) (a:Fin r) (j:ℕ) (P:ℝ)
    (pos:0≤P) (n1:1≤n) (depth:h≤τ+14)
    (coef:‖c a‖≤8*Real.sqrt n*(2:ℝ)^τ*P)
    (away:8*cellWidth h < ‖z-cellCenter (cellWidth h) I‖):
    ‖cellCoefficient c z h I a j‖≤(2:ℝ)^(2*τ+16)*n*P:=by
  let B:ℝ:=(2:ℝ)^τ
  let w:=cellWidth h
  let Z:=‖z-cellCenter (cellWidth h) I‖
  have bp:0<B:=by dsimp [B];positivity
  have wp:0<w:=cell_width_positive _
  have az:8*w<Z:=away
  have zp:0<Z:=by linarith
  have lower:B⁻¹/2048≤w:=by rw [←finest_width τ];exact width_antitone depth
  have inv:B⁻¹≤2048*w:=by linarith
  have prod:=mul_le_mul_of_nonneg_left inv bp.le
  rw [mul_inv_cancel₀ bp.ne'] at prod
  have farbig:Z⁻¹≤256*B:=by apply (inv_le_iff_one_le_mul₀ zp).2;nlinarith [mul_lt_mul_of_pos_right az bp]
  have ratio:‖(cellWidth h:ℂ)/(z-cellCenter (cellWidth h) I)‖≤1:=by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos wp]
    exact (div_le_one₀ zp).mpr (by linarith)
  have ns:Real.sqrt n≤n:=by
    have sq:=Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ)≤n)
    have ge:(1:ℝ)≤n:=by exact_mod_cast n1
    nlinarith [Real.sqrt_nonneg (n:ℝ)]
  unfold cellCoefficient
  rw [norm_div,norm_mul,norm_pow,div_eq_mul_inv]
  calc
    _≤(8*Real.sqrt n*B*P*1)*(256*B):=by
      exact mul_le_mul (mul_le_mul coef (pow_le_one₀ (norm_nonneg _) ratio) (by positivity) (by positivity))
        farbig (by positivity) (by positivity)
    _≤(2:ℝ)^(2*τ+16)*n*P:=by
      have mulC:=mul_le_mul_of_nonneg_right ns (show 0≤B^2*P by positivity)
      rw [pow_add,Nat.mul_comm 2 τ,pow_mul];change _≤B^2*2^16*↑n*P
      norm_num;nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) (show 0≤B^2*P by positivity)]
end NLARootBatch.MomentGeometry
end
