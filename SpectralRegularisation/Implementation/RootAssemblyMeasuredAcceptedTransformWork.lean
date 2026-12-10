module

public import SpectralRegularisation.Implementation.RootIndividualPhaseLevelClockWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootLocalStagePotential NLARootIndividualReference NLARootFirstIndividualPhase
def acceptedPhaseRate (p:Parameters):ℝ:=((p.n:ℝ)+1)^(19/10:ℝ)*((p.L:ℝ)+1)^4
def acceptedTransformConstant:ℝ:=((2:ℝ)^24)^2*33^2

theorem accepted_transform_power {u:ℕ}{S N L:ℝ} (hu:1≤u)(hs:1≤S)(hn:1≤N)(hl:1≤L)
    (len:(u:ℝ)≤S*N^(3/2:ℝ)*L):
    (u:ℝ)^NLAPolynomialClientRuntime.exponent 7 ≤ S^2*N^(19/10:ℝ)*L^2:=by
  have zz:NLAPolynomialClientRuntime.exponent 7=(8/7:ℝ):=by norm_num [NLAPolynomialClientRuntime.exponent]
  have zN:0≤N:=by linarith
  have zS:0≤S:=by linarith
  have zL:0≤L:=by linarith
  have pS:S^(8/7:ℝ)≤S^2:=by simpa using Real.rpow_le_rpow_of_exponent_le hs (by norm_num : (8/7:ℝ)≤2)
  have pL:L^(8/7:ℝ)≤L^2:=by simpa using Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (8/7:ℝ)≤2)
  have pN:N^(12/7:ℝ)≤N^(19/10:ℝ):=Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  rw [zz]
  calc _ ≤ (S*N^(3/2:ℝ)*L)^(8/7:ℝ):=Real.rpow_le_rpow (by positivity) len (by norm_num)
       _ = S^(8/7:ℝ)*N^(12/7:ℝ)*L^(8/7:ℝ):=by
         rw [Real.mul_rpow (mul_nonneg zS (Real.rpow_nonneg zN _)) zL,Real.mul_rpow zS (Real.rpow_nonneg zN _),←Real.rpow_mul zN];norm_num
       _ ≤ _:=by gcongr

theorem accepted_transform_charges (p:Parameters){Ab u:ℕ}(amp:(Ab:ℝ)≤2+128*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)))
    (hu:1≤u)(hs:u≤commonSize (p.n+Ab)):
    (u:ℝ)^NLAPolynomialClientRuntime.exponent 7≤acceptedTransformConstant*acceptedPhaseRate p ∧
     ((Nat.clog 2 u:ℝ)+4)^2*(u:ℝ)^NLAPolynomialClientRuntime.exponent 7≤acceptedTransformConstant*acceptedPhaseRate p:=by
  have hn:(1:ℝ)≤(p.n:ℝ)+1:=by linarith only [Nat.cast_nonneg p.n (α:=ℝ)]
  have hl:(1:ℝ)≤(p.L:ℝ)+1:=by linarith only [Nat.cast_nonneg p.L (α:=ℝ)]
  have pw:=accepted_transform_power hu (by norm_num : (1:ℝ)≤2^24) hn hl (round_transform_length p amp hs)
  have lL:Nat.clog 2 (p.L+1)≤p.L:=Nat.clog_le_of_le_pow p.L.lt_two_pow_self
  have lng:Nat.clog 2 u+4≤33*(p.L+1):=by
    have old:=round_transform_log p amp hs;have d:=dimension_log_within_level p;unfold roundPhaseLog at old;omega
  have sz:(Nat.clog 2 u:ℝ)+4≤33*((p.L:ℝ)+1):=by exact_mod_cast lng
  have sq:=pow_le_pow_left₀ (by positivity:(0:ℝ)≤(Nat.clog 2 u:ℝ)+4) sz 2
  have q:((Nat.clog 2 u:ℝ)+4)^2*(u:ℝ)^NLAPolynomialClientRuntime.exponent 7≤acceptedTransformConstant*acceptedPhaseRate p:=by
    calc _ ≤(33*((p.L:ℝ)+1))^2*((2^24:ℝ)^2*((p.n:ℝ)+1)^(19/10:ℝ)*((p.L:ℝ)+1)^2):=
          mul_le_mul sq pw (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
         _ = _:=by unfold acceptedTransformConstant acceptedPhaseRate;ring
  have one:(1:ℝ)≤((Nat.clog 2 u:ℝ)+4)^2:=by nlinarith only [Nat.cast_nonneg (Nat.clog 2 u) (α:=ℝ),sq_nonneg (Nat.clog 2 u:ℝ)]
  exact ⟨le_trans (by simpa using (mul_le_mul_of_nonneg_right one (Real.rpow_nonneg (by positivity : 0≤(u:ℝ)) _) )) q,q⟩
end NLARootBatch.LocalTarget
end
