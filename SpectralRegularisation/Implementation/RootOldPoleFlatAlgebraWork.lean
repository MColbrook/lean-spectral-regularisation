module

public import SpectralRegularisation.Implementation.RootOldPoleDirectionsWork

@[expose] public section

/-! The actual normalized flat vector and stored scalar core implement
exactly the paper's old-pole rank-one update. The ordinary dual row and
the conjugate-dual direction are related explicitly, with no conjugation
silently inserted by a matrix product. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleFlatAlgebra
open DeterministicSpectralRegularisation Matrix NLARootOldPoleDirections
open scoped BigOperators

theorem mulVec_flat {n : ℕ} (X : CMatrix n) (q : Fin n → ℂ) (c : ℝ)
    (hq : ∀ i,q i=(1:ℂ)/(c:ℂ)) :
    X.mulVec q=(c:ℂ)⁻¹ • X.mulVec (fun _=>1) := by
  have hqEq : q=(c:ℂ)⁻¹ • (fun _ : Fin n=>(1:ℂ)) := by
    funext i
    simp only [hq,Pi.smul_apply,smul_eq_mul,mul_one,one_div]
  rw [hqEq,Matrix.mulVec_smul]

theorem vecMul_flat {n : ℕ} (Y : CMatrix n) (q : Fin n → ℂ) (c : ℝ)
    (hq : ∀ i,q i=(1:ℂ)/(c:ℂ)) :
    Matrix.vecMul q Y=(c:ℂ)⁻¹ • Matrix.vecMul (fun _=>1) Y := by
  have hqEq : q=(c:ℂ)⁻¹ • (fun _ : Fin n=>(1:ℂ)) := by
    funext i
    simp only [hq,Pi.smul_apply,smul_eq_mul,mul_one,one_div]
  rw [hqEq,Matrix.smul_vecMul]

theorem star_left_ones {n : ℕ} (Y : CMatrix n) (b : ℝ) (j : Fin n) :
    star (leftDirection Y b j)=(b:ℂ)*(Matrix.vecMul (fun _=>1) Y) j := by
  simp [leftDirection,Matrix.mulVec,Matrix.vecMul,dotProduct,Matrix.conjTranspose_apply]

theorem flat_core_update {n : ℕ} (X Y : CMatrix n) (q : Fin n → ℂ) (c a b sigma : ℝ)
    (hc : c≠0) (hq : ∀ i,q i=(1:ℂ)/(c:ℂ)) :
    Matrix.of (fun i j=>((sigma*a*b*c^2:ℝ):ℂ)*((X.mulVec q) i*(Matrix.vecMul q Y) j))=
      (sigma:ℂ) • outerProduct (rightDirection X a) (leftDirection Y b) := by
  have hC : (c:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hc
  rw [mulVec_flat X q c hq,vecMul_flat Y q c hq]
  ext i j
  simp only [Matrix.of_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,outerProduct]
  rw [star_left_ones]
  change ((sigma*a*b*c^2:ℝ):ℂ)*
      (((c:ℂ)⁻¹*(X.mulVec (fun _=>1)) i)*((c:ℂ)⁻¹*(Matrix.vecMul (fun _=>1) Y) j))=
    (sigma:ℂ)*(((a:ℂ)*(X.mulVec (fun _=>1)) i)*((b:ℂ)*(Matrix.vecMul (fun _=>1) Y) j))
  push_cast
  field_simp [hC] <;> ring

theorem scale_squared_le (n : ℕ) (c : ℝ) (hc : 0 < c)
    (hGram : (1/4:ℝ) ≤ (n:ℝ)/c^2) : c^2 ≤ 4*(n:ℝ) := by
  have hC : 0 < c^2 := sq_pos_of_pos hc
  have h:= (le_div_iff₀ hC).mp hGram
  nlinarith only [h]

theorem core_positive (sigma a b c : ℝ) (hs : 0 < sigma) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) : 0 < sigma*a*b*c^2 := by positivity

theorem core_le_four (n : ℕ) (sigma a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ sigma) (hs1 : sigma ≤ 1) (hb1 : b ≤ 1) (haN : a*(n:ℝ) ≤ 1)
    (hc : c^2 ≤ 4*(n:ℝ)) : sigma*a*b*c^2 ≤ 4 := by
  have hA:=mul_le_mul_of_nonneg_left hc ha
  have hAC : a*c^2 ≤ 4 := by nlinarith only [hA,haN]
  have hB := mul_le_mul_of_nonneg_left hb1 hs
  have hSB : sigma*b ≤ 1 := by nlinarith only [hB,hs1]
  calc
    sigma*a*b*c^2=(sigma*b)*(a*c^2) := by ring
    _ ≤ 1*4 := mul_le_mul hSB hAC (by positivity) (by norm_num)
    _=4 := by norm_num

end NLARootOldPoleFlatAlgebra
end
