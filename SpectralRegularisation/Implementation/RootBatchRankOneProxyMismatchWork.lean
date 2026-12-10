module

public import SpectralRegularisation.Implementation.RootBatchQuantizedPhysicalMarksWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialProxyWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialParametersWork

@[expose] public section

/-! The two rank-one increments use the actual and nominal directions
respectively. The source's Frobenius allowance is at most eta for the
returned phase parameter. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation NLARootLocalStagePotential

theorem tolerance_eta (p : Parameters) : 3*p.radius*signEps p.n p.L≤eta p := by
  have n1 : (1:ℝ)≤p.n:=by exact_mod_cast (show 1≤p.n by have:=p.order;omega)
  have L1 : (1:ℝ)≤p.L:=by exact_mod_cast p.level_positive
  have nn : (0:ℝ)<p.n:=by linarith
  have LL : (0:ℝ)<p.L:=by linarith
  have n6 : (p.n:ℝ)^2≤(p.n:ℝ)^6:=pow_le_pow_right₀ n1 (by decide)
  have l2 : (p.L:ℝ)≤(1+(p.L:ℝ))^2:=by nlinarith only [sq_nonneg (p.L:ℝ),LL.le]
  have growth : (p.n:ℝ)^2*(p.L:ℝ)≤(p.n:ℝ)^6*(1+(p.L:ℝ))^2:=mul_le_mul n6 l2 LL.le (by positivity)
  have coeff : 3*((2:ℝ)^30*(p.n:ℝ)^2*(p.L:ℝ))≤(2:ℝ)^40*(p.n:ℝ)^6*(1+(p.L:ℝ))^2:=by
    norm_num
    nlinarith only [growth,mul_nonneg (sq_nonneg (p.n:ℝ)) LL.le]
  have rsmall:=radius_small p
  have rle : p.radius≤p.delta:=by norm_num at rsmall;linarith [p.delta_positive]
  unfold signEps eta
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  calc
    _ = p.radius*(3*((2:ℝ)^30*(p.n:ℝ)^2*(p.L:ℝ))) := by ring
    _ ≤ _ := mul_le_mul rle coeff (by positivity) p.delta_positive.le

def rankDirection {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) := outerProduct (fun i=>u i) (fun i=>v i)

theorem outer_mismatch {n : ℕ} (u v U V : EuclideanSpace ℂ (Fin n)) (e : ℝ)
    (du : ‖U-u‖≤e) (dv : ‖V-v‖≤e) (un : ‖u‖≤1) (vn : ‖V‖≤1/2) :
    frob (rankDirection u v-rankDirection U V)≤3/2*e := by
  have split : rankDirection u v-rankDirection U V=rankDirection u (v-V)+rankDirection (u-U) V := by
    ext i j;simp [rankDirection,outerProduct,star_sub];ring
  have en : 0≤e:=(norm_nonneg _).trans du
  rw [split]
  calc
    _ ≤ _ := frob_add_le _ _
    _ = ‖u‖*‖v-V‖+‖u-U‖*‖V‖ := by rw [rankDirection,rankDirection,frob_outer,frob_outer]
    _ ≤ 1*e+e*(1/2) := add_le_add (mul_le_mul un (by simpa only [norm_sub_rev v] using dv) (norm_nonneg _) (by norm_num))
      (mul_le_mul (by simpa only [norm_sub_rev u] using du) vn (norm_nonneg _) en)
    _ = _ := by ring

theorem phase_mismatch (p : Parameters) (x : Point p.n) (u v U V : EuclideanSpace ℂ (Fin p.n)) (A : ℕ) (c z : ℂ)
    (phase : PhaseChoice p x (rankDirection u v) (rankDirection U V) A c z)
    (du : ‖U-u‖≤signEps p.n p.L) (dv : ‖V-v‖≤signEps p.n p.L) (un : ‖u‖≤1) (vn : ‖V‖≤1/2) :
    frob (((p.radius:ℂ)*z) • rankDirection u v-((p.radius:ℂ)*z) • rankDirection U V)≤eta p := by
  have nonzero : 1≤2*p.n+64*A:=by have:=p.order;omega
  have one : (1:ℝ)≤((2*p.n+64*A:ℕ):ℝ):=by exact_mod_cast nonzero
  have extra : 1/(500*((2*p.n+64*A:ℕ):ℝ))≤1:=by
    apply (div_le_iff₀ (by linarith)).2;linarith
  have cap : ‖z‖≤2:=by linarith [phase.radius.2]
  have eps : 0≤signEps p.n p.L:=(norm_nonneg _).trans du
  have outer:=outer_mismatch u v U V (signEps p.n p.L) du dv un vn
  rw [←smul_sub,frob_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.radius_positive]
  calc
    _ ≤ (p.radius*2)*(3/2*signEps p.n p.L) := mul_le_mul
      (mul_le_mul_of_nonneg_left cap p.radius_positive.le) outer (frob_nonneg _) (by positivity [p.radius_positive])
    _ = 3*p.radius*signEps p.n p.L := by ring
    _ ≤ _ := tolerance_eta p

end NLARootBatch.Gather
end
