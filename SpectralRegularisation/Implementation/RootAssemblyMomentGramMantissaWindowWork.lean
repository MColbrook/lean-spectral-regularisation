module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramMantissaErrorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentConstruction
open NLARootBatch.Packed
theorem gram_mantissa_window {n p:ℕ} {x:ℝ} (small:|x|≤17):
    let b:=momentPackingBits n p
    let z:=meshInt (x/32) (groupMesh b)
    |(z:ℝ)*groupMesh b|≤1 ∧ -(groupMantissa b:ℤ)≤z ∧ z≤(groupMantissa b:ℤ):=by
  intro b z
  have h:0<groupMesh b:=by unfold groupMesh groupScale;positivity
  have meshSmall:64*groupMesh b≤1:=(gram_integer_accuracy n p).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num:(1:ℝ)≤2)))
  have near:=abs_le.mp (gram_mantissa_scalar x h).2
  change -(32*groupMesh b)≤x-32*(z:ℝ)*groupMesh b ∧ x-32*(z:ℝ)*groupMesh b≤32*groupMesh b at near
  have abs:=abs_le.mp small
  have size:|(z:ℝ)*groupMesh b|≤1:=abs_le.mpr ⟨by linarith only [near.2,abs.1,meshSmall],by linarith only [near.1,abs.2,meshSmall]⟩
  have cap:(1:ℝ)≤(groupMantissa b:ℝ)*groupMesh b:=by
    have budget:(2*1)^4≤2^b:=by
      change 2^4≤2^b;apply Nat.pow_le_pow_right (by decide);dsimp [b,momentPackingBits];omega
    obtain ⟨_,_,_,_,one⟩:=dyadic_target_choices 1 b (by decide) budget
    exact one
  have both:=abs_le.mp size
  have hi:(z:ℝ)≤(groupMantissa b:ℝ):=(mul_le_mul_iff_left₀ h).mp (both.2.trans cap)
  have lo:-(groupMantissa b:ℝ)≤(z:ℝ):=by apply (mul_le_mul_iff_left₀ h).mp;rw [neg_mul];linarith only [cap,both.1]
  exact ⟨size,by exact_mod_cast lo,by exact_mod_cast hi⟩
end NLARootBatch.MomentConstruction
end
