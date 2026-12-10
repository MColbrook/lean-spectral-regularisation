module

public import SpectralRegularisation.Implementation.RootIndividualPhaseClockAbsorptionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open NLARootLocalStagePotential NLARootFirstIndividualPhase NLAExternalUniformMatrixBackend

theorem dimension_log_within_level (p : Parameters) : Nat.clog 2 (p.n+1)≤p.L := by
  apply Nat.clog_le_of_le_pow
  have hn : (2:ℝ)≤p.n:=by exact_mod_cast p.order
  have d1 : p.delta≤1:=by linarith only [p.delta_half]
  have np : (0:ℝ)≤(p.n:ℝ)+1:=by positivity
  have h : (p.n:ℝ)+1≤64*(p.n:ℝ)/p.delta:=by
    apply (le_div_iff₀ p.delta_positive).mpr
    have := mul_le_mul_of_nonneg_left d1 np
    linarith
  exact_mod_cast h.trans p.level_cover

theorem original_round_phase_clock (be : UniformBackend) (p : Parameters) {Ab A : ℕ}
    (amplitude : (Ab:ℝ)≤2+128*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)))
    (ad : A≤2*Ab) :
    clock be p.n Ab A ≤ (81*absorptionConstant be+4*33^2*((2:ℝ)^24)^2*variablePhaseConstant)*
      ((p.n:ℝ)+1)^2*(p.L:ℝ)^4 := by
  have L : (1:ℝ)≤p.L:=by exact_mod_cast p.level_positive
  have lg:=dimension_log_within_level p
  have lL : Nat.clog 2 (p.L+1)≤p.L:=Nat.clog_le_of_le_pow p.L.lt_two_pow_self
  have lR : (Nat.clog 2 (p.n+1):ℝ)≤(p.L:ℝ):=by exact_mod_cast lg
  have size : (roundPhaseLog p:ℝ)≤33*(p.L:ℝ):=by
    have h : roundPhaseLog p≤33*p.L:=by unfold roundPhaseLog; have := p.level_positive; omega
    exact_mod_cast h
  have eL : (p.L:ℝ)+1≤2*(p.L:ℝ):=by linarith only [L]
  have rL : (Nat.clog 2 (p.n+1):ℝ)+2≤3*(p.L:ℝ):=by linarith only [lR,L]
  have ub : rate p.n≤81*((p.n:ℝ)+1)^2*(p.L:ℝ)^4 := by
    unfold rate
    calc
      _ ≤ ((p.n:ℝ)+1)^2*(3*(p.L:ℝ))^4:=by gcongr
      _ = _ :=by ring
  have c : transformCharge p≤4*33^2*((2:ℝ)^24)^2*((p.n:ℝ)+1)^2*(p.L:ℝ)^4 := by
    unfold transformCharge
    calc
      _ ≤ ((2:ℝ)^24)^2*((p.n:ℝ)+1)^2*(2*(p.L:ℝ))^2*(33*(p.L:ℝ))^2:=by gcongr
      _ = _:=by ring
  have pos : 0≤variablePhaseConstant:=by
    unfold variablePhaseConstant
    linarith only [NLAPhaseWeightRuntime.clockConstant_positive 7,NLAPhaseMultipointRuntime.clockConstant_positive 7]
  have first:=mul_le_mul_of_nonneg_left ub (absorptionConstant_positive be).le
  have second:=mul_le_mul_of_nonneg_left c pos
  exact (round_phase_clock be p amplitude ad).trans (by nlinarith only [first,second])

end NLARootIndividualReference
end
