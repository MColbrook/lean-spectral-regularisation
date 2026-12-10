module

public import SpectralRegularisation.Implementation.RootBatchPenaltyMeshErrorWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialParametersWork
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! The integer precision and multiplier bounds here follow from the
paper's original runtime parameters. They do not appear as additional
accuracy premises in the penalty query. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootBatch.Log

def penaltyBits (n L : ℕ) := 40+10*Nat.clog 2 (2*n*(1+L))
def penaltyMesh (p : Parameters) : ℝ := p.delta/(2:ℝ)^(penaltyBits p.n p.L)

theorem paper_mesh (p : Parameters) : 0<penaltyMesh p ∧
    penaltyMesh p≤p.delta/((2:ℝ)^40*(p.n:ℝ)^4*(1+(p.L:ℝ))^2) := by
  let k:=Nat.clog 2 (2*p.n*(1+p.L))
  let q:ℝ:=(2:ℝ)^k
  have n1 : (1:ℝ)≤p.n:=by exact_mod_cast (show 1≤p.n by have:=p.order;omega)
  have l1 : (1:ℝ)≤1+(p.L:ℝ):=by simp
  have q1 : (1:ℝ)≤q:=by dsimp [q];exact one_le_pow₀ (by norm_num)
  have cover : (2*(p.n:ℝ)*(1+(p.L:ℝ)))≤q:=by
    dsimp [q,k]
    exact_mod_cast (Nat.le_pow_clog (by decide : 1<2) (2*p.n*(1+p.L)))
  have growN : (p.n:ℝ)≤(p.n:ℝ)*(1+(p.L:ℝ)):=le_mul_of_one_le_right (by positivity) l1
  have growL : 1+(p.L:ℝ)≤(p.n:ℝ)*(1+(p.L:ℝ)):=le_mul_of_one_le_left (by positivity) n1
  have twice : (p.n:ℝ)*(1+(p.L:ℝ))≤2*(p.n:ℝ)*(1+(p.L:ℝ)):=by
    linarith only [mul_nonneg (show 0≤(p.n:ℝ) by positivity) (show 0≤1+(p.L:ℝ) by positivity)]
  have cn : (p.n:ℝ)≤q:=growN.trans (twice.trans cover)
  have cl : 1+(p.L:ℝ)≤q:=growL.trans (twice.trans cover)
  have both : (p.n:ℝ)^4*(1+(p.L:ℝ))^2≤q^4*q^2:=
    mul_le_mul (pow_le_pow_left₀ (by positivity) cn _) (pow_le_pow_left₀ (by positivity) cl _) (by positivity) (by positivity)
  have cq : q^4*q^2≤q^10:=by rw [←pow_add];exact pow_le_pow_right₀ q1 (by decide)
  have expand : (2:ℝ)^(penaltyBits p.n p.L)=(2:ℝ)^40*q^10:=by
    dsimp [penaltyBits,q,k];rw [pow_add,Nat.mul_comm 10, pow_mul]
  constructor
  · exact div_pos p.delta_positive (by positivity)
  · unfold penaltyMesh
    rw [expand]
    apply div_le_div_of_nonneg_left p.delta_positive.le (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (both.trans cq) (by positivity)

theorem paper_multiplier (p : Parameters) :
    |2*nu p*p.radius| *p.delta≤(2:ℝ)^10*(p.n:ℝ)^2*(1+(p.L:ℝ)) := by
  have nu0:=nu_positive p
  have rad:=p.radius_positive
  rw [abs_of_nonneg (by positivity)]
  calc
    2*nu p*p.radius*p.delta=nu p*(2*p.radius)*p.delta:=by ring
    _ ≤ nu p*(p.delta/(2:ℝ)^18)*p.delta:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (radius_small p).le nu0.le) p.delta_positive.le
    _ = 64*(p.n:ℝ)^2*(p.L:ℝ):=by
      unfold nu
      field_simp [ne_of_gt p.delta_positive]
      <;> ring
    _ ≤ _ :=by
      have a : 0≤(p.n:ℝ)^2:=sq_nonneg _
      have b : 0≤(p.n:ℝ)^2*(p.L:ℝ):=by positivity
      norm_num
      nlinarith only [a,b]

theorem paper_base_coefficient (p : Parameters) (E A : CMatrix p.n) (u v : Fin p.n→ℝ)
    (hu : ∀ i,|u i|≤1) (hv : ∀ i,|v i|≤1)
    (real : ∀ i j,|(A i j).re-(E i j).re|≤penaltyMesh p)
    (imag : ∀ i j,|(A i j).im-(E i j).im|≤penaltyMesh p) :
    ‖coefficient p A (realDirection u v)-coefficient p E (realDirection u v)‖≤1/100 :=
  phase_mesh_error p E A u v _ hu hv real imag (paper_mesh p).2 (paper_multiplier p)

end NLARootBatch.Proxy
end
