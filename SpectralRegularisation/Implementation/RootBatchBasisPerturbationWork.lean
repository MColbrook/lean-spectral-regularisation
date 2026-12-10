module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Perturbation bound used at the adopted-basis return. The fine absolute
column error leaves enough precision for both inverse basis factors.
All operators use the Euclidean operator norm. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.BasisPerturbation
open Matrix
open scoped Matrix.Norms.L2Operator

theorem inverse_power_budget {H : ℝ} (large : 100≤H) {k : ℕ} (hk : 1≤k) :
    H⁻¹^k≤1/100 := by
  have pos : 0<H:=by linarith
  have inv : H⁻¹≤(1/100:ℝ):=by
    simpa only [one_div] using (inv_le_inv₀ pos (by norm_num : (0:ℝ)<100)).mpr large
  simpa only [pow_one] using (pow_le_pow_of_le_one (inv_pos.mpr pos).le
    (show H⁻¹≤1 by linarith) hk).trans (show H⁻¹^1≤1/100 by simpa using inv)

theorem power_cancel (H η : ℝ) (nz : H≠0) (a c : ℕ) :
    H^a*(η*H⁻¹^(a+c)) = η*H⁻¹^c := by
  rw [pow_add]
  have u : H^a*H⁻¹^a=1:=by rw [←mul_pow,mul_inv_cancel₀ nz,one_pow]
  calc
    _ = (H^a*H⁻¹^a)*(η*H⁻¹^c):=by ring
    _ = _:=by rw [u,one_mul]

theorem inverse_difference {n : ℕ} (X Y V U : Matrix (Fin n) (Fin n) ℂ)
    (vx : V*X=1) (yu : Y*U=1) : V-U=V*(Y-X)*U := by
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc V Y U,yu,vx,Matrix.mul_one,Matrix.one_mul]

theorem adopted_errors {n : ℕ} (hn : 2≤n) (H η : ℝ) (large : 100≤H) (hp : 0≤η) (ho : η≤1)
    (X Y V U : Matrix (Fin n) (Fin n) ℂ) (vx : V*X=1) (yu : Y*U=1)
    (fine : ‖X-Y‖≤H^(18*n)*(η*H⁻¹^(100*n)))
    (v : ‖V‖≤2*H^(32*n)) (u : ‖U‖≤H^(32*n)) : ‖X-Y‖≤1/100 ∧ ‖V-U‖≤1/50 := by
  have pos : 0<H:=by linarith
  have tiny (a : ℕ) (ha : 1≤a) : η*H⁻¹^a≤1/100:=
    (mul_le_mul_of_nonneg_right ho (by positivity)).trans (by simpa using inverse_power_budget large ha)
  have fine' : ‖Y-X‖≤H^(18*n)*(η*H⁻¹^(100*n)):=by rwa [norm_sub_rev]
  constructor
  · have eq : H^(18*n)*(η*H⁻¹^(100*n))=η*H⁻¹^(82*n):=by
      rw [show 100*n=18*n+82*n by omega,power_cancel H η pos.ne']
    exact fine.trans (eq.le.trans (tiny _ (by omega)))
  · rw [inverse_difference X Y V U vx yu]
    calc
      _ ≤ (‖V‖*‖Y-X‖)*‖U‖:=(norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ((2*H^(32*n))*(H^(18*n)*(η*H⁻¹^(100*n))))*H^(32*n):=
        mul_le_mul (mul_le_mul v fine' (norm_nonneg _) (by positivity)) u (norm_nonneg _) (by positivity)
      _ = 2*(H^(82*n)*(η*H⁻¹^(100*n))):=by
        rw [show 82*n=32*n+18*n+32*n by omega,pow_add,pow_add];ring
      _ = 2*(η*H⁻¹^(18*n)):=by
        rw [show 100*n=82*n+18*n by omega,power_cancel H η pos.ne']
      _ ≤ 2*(1/100):=mul_le_mul_of_nonneg_left (tiny _ (by omega)) (by norm_num)
      _ = _:=by norm_num

end NLARootBatch.BasisPerturbation
end
