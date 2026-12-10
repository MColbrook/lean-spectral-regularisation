module

public import SpectralRegularisation.Implementation.RootBatchMeasuredComplexChainWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.MomentConstruction
open NLARootBatch.Packed

/-- The literal packed-product error is bounded at its chosen bit precision,
rather than relying on the weaker fixed polynomial accuracy of a selected row. -/
theorem packed_tolerance_scale_bound (N b : ℕ) (N1 : 1≤N) :
    16*rowTolerance N b ≤ 288*(N:ℝ)^2/(groupScale b)^7 := by
  have s1 : 1≤groupScale b := by unfold groupScale; exact_mod_cast Nat.one_le_pow _ _ (by decide : 0<2)
  have sp : 0<groupScale b := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) s1
  have nr : (1:ℝ)≤N := by exact_mod_cast N1
  have identity : 16*rowTolerance N b*(groupScale b)^7 =
      256*(N:ℝ)^2+32*(N:ℝ)/groupScale b := by
    unfold rowTolerance groupMesh
    field_simp
    ring
  apply (le_div_iff₀ (pow_pos sp 7)).mpr
  rw [identity]
  have quotient : (N:ℝ)/groupScale b≤N := div_le_self (by positivity) s1
  have square : (N:ℝ)≤(N:ℝ)^2 := by nlinarith
  rw [mul_div_assoc]
  linarith

theorem packed_tolerance_inverse (N b p c : ℕ) (N1 : 1≤N)
    (nc : N≤2^c) (bits : 9+2*c+p≤7*b) :
    16*rowTolerance N b≤((2:ℝ)^p)⁻¹ := by
  have natCap : 288*N^2*2^p≤(2^b)^7 := by
    calc
      _ ≤ 2^9*(2^c)^2*2^p := by gcongr; norm_num
      _ = 2^(9+2*c+p) := by simp only [←pow_mul,←pow_add]; congr 1 <;> omega
      _ ≤ 2^(7*b) := Nat.pow_le_pow_right (by decide) bits
      _ = (2^b)^7 := by rw [←pow_mul]; congr 1; omega
  have cap : 288*(N:ℝ)^2*(2:ℝ)^p≤(groupScale b)^7 := by
    unfold groupScale
    exact_mod_cast natCap
  have sp : 0<groupScale b := by unfold groupScale; positivity
  calc
    _ ≤ 288*(N:ℝ)^2/(groupScale b)^7 := packed_tolerance_scale_bound N b N1
    _ ≤ ((2:ℝ)^p)⁻¹ := by
      rw [inv_eq_one_div]
      apply (div_le_div_iff₀ (pow_pos sp _) (by positivity : (0:ℝ)<2^p)).mpr
      simpa only [one_mul] using cap

def momentPackingBits (N p : ℕ) : ℕ := p+20*Nat.clog 2 (2*N)+64

theorem moment_packing_error (N p : ℕ) (N1 : 1≤N) :
    16*rowTolerance N (momentPackingBits N p)≤((2:ℝ)^p)⁻¹ := by
  apply packed_tolerance_inverse N (momentPackingBits N p) p (Nat.clog 2 (2*N)) N1
  · exact (show N≤2*N by omega).trans (Nat.le_pow_clog (by decide) _)
  · unfold momentPackingBits
    omega

theorem moment_packing_budget (N p : ℕ) : (2*N)^4≤2^(momentPackingBits N p) := by
  have base : 2*N≤2^(Nat.clog 2 (2*N)) := Nat.le_pow_clog (by decide) _
  calc
    _ ≤ (2^(Nat.clog 2 (2*N)))^4 := Nat.pow_le_pow_left base _
    _ = 2^(4*Nat.clog 2 (2*N)) := by rw [←pow_mul]; congr 1; omega
    _ ≤ 2^(momentPackingBits N p) := Nat.pow_le_pow_right (by decide) (by unfold momentPackingBits; omega)

end NLARootBatch.MomentConstruction
end
