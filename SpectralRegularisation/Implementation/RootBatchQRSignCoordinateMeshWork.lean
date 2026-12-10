module

public import SpectralRegularisation.Implementation.RootBatchMeasuredDyadicTargetWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalRealisedSetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace NLARootBatch.Packed
open NLARootBatch.Gather

def signCoordinateMesh (L : ℕ):ℝ:=((2:ℝ)^(42+10*L))⁻¹

theorem reference_mesh_budget {n L : ℕ} (dim : n≤2^L) :
    4*(n:ℝ)^2*signCoordinateMesh L≤signEps n L:=by
  have bound : 1+L≤2^L:=by
    clear dim
    induction L with
    | zero=>decide
    | succ k ih=>rw [pow_succ];omega
  have nd : (n:ℝ)≤(2:ℝ)^L:=by exact_mod_cast dim
  have len : (1:ℝ)+L≤(2:ℝ)^L:=by exact_mod_cast bound
  by_cases z : n=0
  · subst n;simp [signEps]
  · have npos : 0<(n:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero z
    unfold signCoordinateMesh signEps
    apply (le_div_iff₀ (by positivity)).mpr
    have raw : (4*(n:ℝ)^2*((2:ℝ)^40*(n:ℝ)^6*(1+(L:ℝ))^2))≤(2:ℝ)^(42+10*L):=by
      calc _ = 4*2^40*(n:ℝ)^8*(1+(L:ℝ))^2:=by ring
           _ ≤ 4*2^40*((2:ℝ)^L)^8*((2:ℝ)^L)^2:=by gcongr
           _ = _:=by rw [pow_add,show 10*L=L*8+L*2 by omega,pow_add,pow_mul,pow_mul];ring
    calc _ = (4*(n:ℝ)^2*((2:ℝ)^40*(n:ℝ)^6*(1+(L:ℝ))^2))/((2:ℝ)^(42+10*L)):=by ring
         _ ≤ _:= (div_le_one₀ (by positivity)).mpr raw

theorem reference_group_mesh {L b : ℕ} (precision : 42+10*L≤7*b) :
    groupScale b*groupMesh b≤signCoordinateMesh L ∧ groupMesh b≤signCoordinateMesh L/groupScale b:=by
  have powle : (2:ℝ)^(42+10*L)≤(2:ℝ)^(7*b):=pow_le_pow_right₀ (by norm_num) precision
  have pos : 0<groupScale b:=by unfold groupScale;positivity
  have first : groupScale b*groupMesh b≤signCoordinateMesh L:=by
    have eq : groupScale b*groupMesh b=((2:ℝ)^(7*b))⁻¹:=by
      rw [show 7*b=b*7 by omega,pow_mul]
      simp only [groupMesh,groupScale,Nat.cast_pow,Nat.cast_ofNat]
      field_simp
    rw [eq];exact inv_anti₀ (by positivity) powle
  exact ⟨first,(le_div_iff₀ pos).mpr (by simpa only [mul_comm] using first)⟩
end NLARootBatch.Packed
end
