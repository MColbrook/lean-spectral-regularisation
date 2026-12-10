module

public import SpectralRegularisation.Implementation.RootBatchMatchedWorkingScalesWork

@[expose] public section

/-! The logarithmically nearest dyadic endpoint can be determined by
comparing twice the squared norm with the square of the upper endpoint.
Both squared inequalities survive inversion and permit the norm error
of the physical mixed-moment table. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed

def lowerLength (r : ℝ) := if 1<r then r⁻¹ else r
def nearestUpper (w upper : ℝ) := if 2*w<upper^2 then upper/2 else upper
def restoredScale (r upper : ℝ) := if 1<r then (nearestUpper ((lowerLength r)^2) upper)⁻¹
  else nearestUpper ((lowerLength r)^2) upper

theorem nearest_upper_window (r u : ℝ) (rp : 0<r) (lo : u/2<r) (hi : r≤u) :
    0<nearestUpper (r^2) u ∧ r^2≤2*(nearestUpper (r^2) u)^2 ∧ (nearestUpper (r^2) u)^2≤2*r^2 := by
  have pos : 0<u:=rp.trans_le hi
  have ur := (sq_le_sq₀ rp.le pos.le).2 hi
  have lr := (sq_lt_sq₀ (by positivity : 0≤u/2) rp.le).2 lo
  unfold nearestUpper
  split_ifs with test
  · exact ⟨by positivity,by nlinarith,by nlinarith⟩
  · exact ⟨pos,by nlinarith,by linarith⟩

theorem restored_window (r u : ℝ) (rp : 0<r) (lo : u/2<lowerLength r) (hi : lowerLength r≤u) :
    0<restoredScale r u ∧ r^2≤2*(restoredScale r u)^2 ∧ (restoredScale r u)^2≤2*r^2 := by
  by_cases h : 1<r
  · simp only [lowerLength,if_pos h] at lo hi
    obtain ⟨qp,small,large⟩:=nearest_upper_window r⁻¹ u (inv_pos.mpr rp) lo hi
    let q:=nearestUpper (r⁻¹^2) u
    change 0<q at qp
    change q^2≤2*(r⁻¹)^2 at large
    change (r⁻¹)^2≤2*q^2 at small
    rw [inv_pow,←div_eq_mul_inv] at large
    have product:=(le_div_iff₀ (sq_pos_of_pos rp)).1 large
    rw [inv_pow,←one_div] at small
    have invProduct:=(div_le_iff₀ (sq_pos_of_pos rp)).1 small
    simp only [restoredScale,lowerLength,if_pos h]
    change 0<q⁻¹ ∧ r^2≤2*(q⁻¹)^2 ∧ (q⁻¹)^2≤2*r^2
    refine ⟨inv_pos.mpr qp,?_,?_⟩
    · rw [inv_pow,←div_eq_mul_inv];apply (le_div_iff₀ (sq_pos_of_pos qp)).2
      simpa only [mul_comm] using product
    · rw [inv_pow,←one_div];apply (div_le_iff₀ (sq_pos_of_pos qp)).2
      nlinarith only [invProduct]
  · simpa only [restoredScale,lowerLength,if_neg h] using nearest_upper_window r u rp
      (by simpa only [lowerLength,if_neg h] using lo) (by simpa only [lowerLength,if_neg h] using hi)

theorem true_scale_window (N P V : ℝ) (np : 0≤N) (pp : 0<P) (vp : 0≤V)
    (near : 399*N/400≤V ∧ V≤401*N/400) (word : ℝ) (estimate : 19*V^2/20≤word ∧ word≤21*V^2/20)
    (lower : word≤2*P^2) (upper : P^2≤2*word) : N/2≤P ∧ P≤2*N := by
  have a:=(sq_le_sq₀ (by positivity : 0≤399*N/400) vp).2 near.1
  have b:=(sq_le_sq₀ vp (by positivity : 0≤401*N/400)).2 near.2
  constructor
  · apply (sq_le_sq₀ (by positivity) pp.le).mp;nlinarith only [a,estimate.1,lower,sq_nonneg N]
  · apply (sq_le_sq₀ pp.le (by positivity)).mp;nlinarith only [b,estimate.2,upper,sq_nonneg N]
end NLARootBatch.Packed
end
