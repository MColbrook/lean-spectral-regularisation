module

public import SpectralRegularisation.Implementation.RootAssemblyCurrentChildSizeWork
public import SpectralRegularisation.Implementation.RootAssemblyRecurrenceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootAssemblyRecurrence

theorem real_floor_half {n m a b:ℕ} (pos:0<b) (one:1≤m) (next:n^a<(m+1)^b):
    (n:ℝ)^((a:ℝ)/(b:ℝ))/2≤m:=by
  have hb:(b:ℝ)≠0:=by exact_mod_cast pos.ne'
  have power:((n:ℝ)^((a:ℝ)/(b:ℝ)))^b=(n:ℝ)^a:=by
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg n),div_mul_cancel₀ _ hb,Real.rpow_natCast]
  have strict:(n:ℝ)^a<((m:ℝ)+1)^b:=by exact_mod_cast next
  have small:(n:ℝ)^((a:ℝ)/(b:ℝ))<(m:ℝ)+1:=by
    by_contra! h
    exact (not_lt_of_ge ((pow_le_pow_left₀ (by positivity) h b).trans_eq power)) strict
  have om:(1:ℝ)≤m:=by exact_mod_cast one
  linarith

def depthExponent (depth:ℕ):ℝ:=if depth=0 then 947/1000 else 39/50

theorem phase_mass_half (p:Parameters) (acc:accelerated p):
    (p.n:ℝ)^depthExponent p.depth/2≤(paperM p.n p.depth:ℝ):=by
  have gate:=not_lt.mpr acc.2
  rw [paperM,if_neg gate]
  rcases (show p.depth=0 ∨ p.depth=1 by have h:=acc.1;omega) with h|h
  · obtain ⟨one,_,_,next,_⟩:=NLARootPhaseParameters.phaseM_zero_spec p.n p.order
    simpa [depthExponent,h] using real_floor_half (by decide : 0<1000) one next
  · obtain ⟨one,_,_,next,_⟩:=NLARootPhaseParameters.phaseM_one_spec p.n p.order
    simpa [depthExponent,h] using real_floor_half (by decide : 0<50) one next

theorem cutoff_with_phase_mass (p:Parameters):
    Q p≤(2:ℝ)^70*(p.n:ℝ)^2*Real.sqrt p.L/(p.delta*Real.sqrt (paperM p.n p.depth)):=by
  have hn:0<(p.n:ℝ):=by exact_mod_cast (show 0<p.n by have h:=p.order;omega)
  have hl:0<(p.L:ℝ):=by exact_mod_cast (show 0<p.L by have h:=p.level_positive;omega)
  have hm:0<(paperM p.n p.depth:ℝ):=by exact_mod_cast (paperM_bounds p).1
  have hd:=p.delta_positive
  have hr:=p.radius_positive
  have rhs:= (div_lt_iff₀ (by positivity:0<(2:ℝ)^40*(p.n:ℝ)^2*(p.L:ℝ))).mp p.radius_next
  have sq:(p.delta*Real.sqrt (paperM p.n p.depth))^2≤((2:ℝ)^21*(p.n:ℝ)*Real.sqrt p.L*p.radius)^2:=by
    calc
      _ = p.delta^2*(paperM p.n p.depth:ℝ):=by rw [mul_pow,Real.sq_sqrt hm.le]
      _ ≤ _:=rhs.le.trans_eq (by simp only [mul_pow,Real.sq_sqrt hl.le];ring)
  have lin:=(sq_le_sq₀ (by positivity) (by positivity)).mp sq
  have qeq:Q p=(2:ℝ)^25*(p.n:ℝ)/p.radius:=by unfold Q M;ring
  rw [qeq]
  apply (div_le_div_iff₀ hr (by positivity)).mpr
  calc
    _ ≤ (2:ℝ)^25*(p.n:ℝ)*((2:ℝ)^21*(p.n:ℝ)*Real.sqrt p.L*p.radius):=by gcongr
    _ = (2:ℝ)^46*((p.n:ℝ)^2*Real.sqrt p.L*p.radius):=by ring
    _ ≤ (2:ℝ)^70*((p.n:ℝ)^2*Real.sqrt p.L*p.radius):=by gcongr <;> norm_num
    _ = _:=by ring

theorem actual_accelerated_cutoff (p:Parameters) (acc:accelerated p):
    Q p≤(2:ℝ)^71*(1/p.delta)*Real.sqrt p.L*(p.n:ℝ)^(2-depthExponent p.depth/2) ∧
    262144*Q p*Real.sqrt ((p.n:ℝ)*p.L)≤(2:ℝ)^89*(1/p.delta)*(p.L:ℝ)*(p.n:ℝ)^((5-depthExponent p.depth)/2):=
  accelerated_cutoff (by exact_mod_cast (show 0<p.n by have h:=p.order;omega)) (Nat.cast_nonneg _)
    (by exact_mod_cast (paperM_bounds p).1) p.delta_positive (phase_mass_half p acc) (cutoff_with_phase_mass p)
end NLARootIndividualReference
end
