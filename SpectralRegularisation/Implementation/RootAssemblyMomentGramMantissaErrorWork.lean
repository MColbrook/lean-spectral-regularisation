module

public import SpectralRegularisation.Implementation.RootBatchMomentPackedPrecisionWork
public import SpectralRegularisation.Implementation.RootBatchPackedSignUniqueQuantizationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open NLARootBatch.Packed
theorem gram_integer_accuracy (n p:ℕ):64*groupMesh (momentPackingBits n p)≤((2:ℝ)^p)⁻¹:=by
  let b:=momentPackingBits n p
  have h:6+p≤b*8:=by simp [b,momentPackingBits];omega
  have natBound:(64:ℕ)*2^p≤(2^b)^8:=by rw [←pow_mul,show (64:ℕ)=2^6 by decide,←pow_add];exact Nat.pow_le_pow_right (by decide) h
  have realBound:64*(2:ℝ)^p≤(groupScale b)^8:=by unfold groupScale;exact_mod_cast natBound
  change 64*(groupScale b)⁻¹^8≤((2:ℝ)^p)⁻¹
  have sb:0<groupScale b:=by unfold groupScale;positivity
  calc
    64*(groupScale b)⁻¹^8 = 64/(groupScale b)^8 := by simp [div_eq_mul_inv,inv_pow]
    _ ≤ 1/(2:ℝ)^p := (div_le_div_iff₀ (pow_pos sb _) (by positivity)).2 (by simpa using realBound)
    _ = _ := one_div _

theorem gram_mantissa_scalar (x:ℝ) {h:ℝ} (pos:0<h):
    meshInt x (32*h)=meshInt (x/32) h ∧ |x-32*(meshInt (x/32) h:ℝ)*h|≤32*h:=by
  have eq:x/(32*h)=x/32/h:=by ring
  have m:meshInt x (32*h)=meshInt (x/32) h:=by simp [meshInt,eq]
  refine ⟨m,?_⟩
  have low:=Int.floor_le (x/32/h)
  have high:=Int.lt_floor_add_one (x/32/h)
  change |x-32*((⌊x/32/h⌋:ℤ):ℝ)*h|≤32*h
  have a:= (le_div_iff₀ pos).mp low
  have b:= (div_lt_iff₀ pos).mp high
  apply abs_le.mpr;constructor <;>nlinarith only [a,b,pos]

def gramMantissa (b:ℕ)(z:ℂ):ℂ:=
  ⟨(meshInt (z.re/32) (groupMesh b):ℝ),(meshInt (z.im/32) (groupMesh b):ℝ)⟩
theorem dequantized_gram_error {n p:ℕ} {x trueValue:ℂ} (accuracy:‖x-trueValue‖≤((2:ℝ)^p)⁻¹):
    let b:=momentPackingBits n p
    ‖(32*(groupMesh b:ℂ))*gramMantissa b x-trueValue‖≤2*((2:ℝ)^p)⁻¹:=by
  intro b
  have h:0<groupMesh b:=by unfold groupMesh groupScale;positivity
  have re:=(gram_mantissa_scalar x.re h).2
  have im:=(gram_mantissa_scalar x.im h).2
  let y:ℂ:=(32*(groupMesh b:ℂ))*gramMantissa b x
  have ce:‖x-y‖≤64*groupMesh b:=by
    have est:=Complex.norm_le_abs_re_add_abs_im (x-y)
    have r:y.re=32*(meshInt (x.re/32) (groupMesh b):ℝ)*groupMesh b:=by simp [y,gramMantissa,Complex.mul_re];ring
    have i:y.im=32*(meshInt (x.im/32) (groupMesh b):ℝ)*groupMesh b:=by simp [y,gramMantissa,Complex.mul_im];ring
    rw [Complex.sub_re,Complex.sub_im,r,i] at est
    linarith
  have tri:‖y-trueValue‖≤‖y-x‖+‖x-trueValue‖:=by simpa only [dist_eq_norm] using dist_triangle y x trueValue
  rw [norm_sub_rev y x] at tri
  have meshBound:64*groupMesh b≤((2:ℝ)^p)⁻¹:=gram_integer_accuracy n p
  change ‖y-trueValue‖≤_
  linarith
end NLARootBatch.MomentConstruction
end
