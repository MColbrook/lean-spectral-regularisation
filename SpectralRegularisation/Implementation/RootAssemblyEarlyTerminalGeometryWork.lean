module

public import SpectralRegularisation.Implementation.RootAssemblyThreeDecodedStagesWork
public import SpectralRegularisation.Implementation.RootAssemblyPositiveTerminalQuantitiesWork
public import SpectralRegularisation.Implementation.RootAssemblyUnconditionalTerminalSolverWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
namespace NLARootDepthTwo
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference NLARootAssemblyFinal
open scoped Matrix.Norms.L2Operator BigOperators

/-- A sub-threshold depth-one terminal call omits the second accelerated
stage. Its smaller actual factors are dominated by the uniform three-level
inequality with a unit last factor. The padding is numerical only. -/
theorem correct_from_early_terminal {p:Parameters} {A:CMatrix p.n} {o:Output p.n} {d L:ℕ} {B:CMatrix d} {ch:Output d}
    (depth:p.depth=0) (entry:StageEstimate p A o B ch) (ord:2≤d) (small:d<2^20)
    (correct:CorrectOutput B (p.delta/64) ((2:ℝ)^100) ch) (terminal:Quantities B (p.delta/64) ch L):
    CorrectOutput A p.delta threeStageConstant o:=by
  have pos:0<p.delta/64:=by have:=p.delta_positive;positivity
  have half:p.delta/64<1/2:=by linarith only [p.delta_half,p.delta_positive]
  obtain ⟨_,_,_,make⟩:=literal_depth_two_entry
  obtain ⟨q0,dim,_,_,_,_,_,dt,_,_,_,_,_⟩:=make d (0:CMatrix d) (p.delta/64) ord (by simp) pos half
  subst d
  have pm:paperM q0.n 1=paperM q0.n q0.depth:=by simp only [paperM,if_pos small]
  let q : Parameters := { q0 with
    depth := 1
    radius_feasible := by simpa only [pm] using q0.radius_feasible
    radius_next := by simpa only [pm] using q0.radius_next }
  have matchL:L≤q.L:=by
    by_contra! less
    have bad:=terminal.level_minimal q.L less
    rw [←dt] at bad
    exact (not_lt_of_ge q.level_cover) bad
  have nr:(1:ℝ)≤q.n:=by exact_mod_cast (show 1≤q.n by have h:=q.order;omega)
  have levels:(L:ℝ)≤q.L:=by exact_mod_cast matchL
  have l1:(1:ℝ)≤q.L:=by exact_mod_cast q.level_positive
  have sqrtL:Real.sqrt L≤(q.L:ℝ):=(Real.sqrt_le_sqrt levels).trans (by exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [mul_nonneg (sub_nonneg.mpr l1) (Nat.cast_nonneg q.L : (0:ℝ)≤q.L)]⟩)
  have rootPower:(q.n:ℝ)*Real.sqrt q.n≤(q.n:ℝ)^(211/100:ℝ):=by
    calc _ = (q.n:ℝ)^(1:ℝ)*(q.n:ℝ)^(1/2:ℝ):=by rw [Real.rpow_one,Real.sqrt_eq_rpow]
         _ = (q.n:ℝ)^((1:ℝ)+1/2):= (Real.rpow_add (by linarith : 0<(q.n:ℝ)) _ _).symm
         _ ≤ _:=Real.rpow_le_rpow_of_exponent_le nr (by norm_num)
  have gapPower:(q.n:ℝ)≤(q.n:ℝ)^(161/100:ℝ):=by
    calc _ = (q.n:ℝ)^(1:ℝ):=(Real.rpow_one _).symm
         _ ≤ _:=Real.rpow_le_rpow_of_exponent_le nr (by norm_num)
  have budget:=terminal.projector_sum
  have lower:=terminal.inverse_spectral_gap
  have hd:q.delta=p.delta/64:=dt
  rw [←hd] at budget lower
  have qd:=q.delta_positive
  have hp:0<q.delta/64:=by positivity
  have hh:q.delta/64<1/2:=by linarith only [q.delta_half]
  obtain ⟨w,R,be,C,code,K,D,_,_,all⟩:=exists_positive_terminal_solver
  obtain ⟨_,test,_,_,_,sys,post⟩:=all 1 (0:CMatrix 1) (q.delta/64) (by decide) (by simp) hp hh
  let one:=decodeOutput 1 test.memory
  obtain ⟨level,quant⟩:=quantities_of_positive_terminal (by decide:0<1) hp hh sys post
  obtain ⟨_,X,W⟩:=post.1 rfl
  have unit:projectorMass one=1:=by
    change (∑ i,‖basisProjector (decodeOutput 1 test.memory).eigenbasis (decodeOutput 1 test.memory).inverseEigenbasis i‖)=1
    rw [X,W];exact (scalar_child 0).2.1
  have e:(5-depthExponent q.depth)/2=(211/100:ℝ):=by norm_num [q,depthExponent]
  have g:2-depthExponent q.depth/2=(161/100:ℝ):=by norm_num [q,depthExponent]
  have mid:StageEstimate q B ch (0:CMatrix 1) one:=by
    refine ⟨by have h:=q.order;omega,fun h=>by simp [q] at h,fun _=>by simp only [one_pow];exact Nat.succ_le_of_lt (pow_pos (by have h:=q.order;omega : 0<q.n) _),?_,?_,?_⟩
    · rw [hd];exact child_output_of_correct correct
    · rw [unit,mul_one,e]
      apply budget.trans
      calc
        _ = (2:ℝ)^36*(1/q.delta)*Real.sqrt L*((q.n:ℝ)*Real.sqrt q.n):=by change _=_;ring
        _ ≤ _:=by gcongr <;> norm_num
    · apply le_trans _ (le_max_left _ _)
      rw [g]
      apply lower.trans
      calc
        _ = (2:ℝ)^33*(1/q.delta)*Real.sqrt L*(q.n:ℝ):=by change _=_;ring
        _ ≤ _:=by gcongr <;> norm_num
  exact correct_from_decoded_stages p q A B 0 o ch one depth rfl hd entry mid (by decide) quant
end NLARootDepthTwo
end
