module

public import SpectralRegularisation.Implementation.RootBatchFourPackedComponentsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.Packed
/-- With eight times the QR column precision, each pair of signed real
products combines to an error at most 2^(-30b) in one output component. -/
theorem qr_component_tolerance (N b : ℕ) (n1 : 1≤N) (budget : (2*N)^4≤2^b) :
    4*rowTolerance N (8*b)≤(groupScale b)⁻¹^30:=by
  let s:=groupScale b
  have floorN : N≤2^b := le_trans (by nlinarith [Nat.le_pow (by omega : 0<4) (a:=2*N)]) budget
  have floor2 : 2≤2^b := le_trans (by nlinarith [Nat.le_pow (by omega : 0<4) (a:=2*N)]) budget
  have ns : (N:ℝ)≤s:=by dsimp [s,groupScale];exact_mod_cast floorN
  have two : (2:ℝ)≤s:=by dsimp [s,groupScale];exact_mod_cast floor2
  have pos : 0<s:=by linarith
  have tower : groupScale (8*b)=s^8:=by simp [s,groupScale,Nat.mul_comm 8 b,pow_mul]
  unfold rowTolerance groupMesh;rw [tower]
  change 4*(N*((s^8)⁻¹^8*(16*N*s^8)+2*(s^8)⁻¹^8))≤s⁻¹^30
  have large : 72≤s^7:=by calc (72:ℝ) ≤ 2^7 := by norm_num
                                  _ ≤ s^7 := by gcongr
  have monot : s^10≤s^34:=pow_le_pow_right₀ (by linarith) (by decide)
  have nnn : 0≤(N:ℝ):=by positivity
  have estimate : 64*(N:ℝ)^2*s^8+8*N≤s^34:=by
    calc
      _ ≤ 64*s^2*s^8+8*s :=by gcongr
      _ ≤ 72*s^10 :=by nlinarith [pow_le_pow_right₀ (by linarith : 1≤s) (show 1≤10 by decide)]
      _ ≤ s^7*s^10 :=by gcongr
      _ = s^17 :=by ring
      _ ≤ s^34 :=pow_le_pow_right₀ (by linarith) (by decide)
  field_simp [ne_of_gt pos]
  nlinarith [mul_nonneg (sub_nonneg.mpr estimate) (pow_nonneg pos.le 30)]
end NLARootBatch.Packed
end
