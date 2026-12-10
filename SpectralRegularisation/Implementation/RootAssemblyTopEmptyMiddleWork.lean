module

public import SpectralRegularisation.Implementation.RootAssemblyMiddleOutputContractsWork
public import SpectralRegularisation.Implementation.RootAssemblyThreeDecodedStagesWork
public import SpectralRegularisation.Implementation.RootAssemblyUnconditionalTerminalSolverWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootDepthOne
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference NLARootDepthTwo
  NLARootAssemblyFinal
open scoped Matrix.Norms.L2Operator BigOperators

/-- If the actual middle call returns with no trailing block, its direct
projector/gap estimate replaces the middle recursive factor. An auxiliary
unit projector supplies the factor one in the numerical inequality only. -/
theorem correct_from_middle_empty {p:Parameters} {A:CMatrix p.n} {o:Output p.n} {d:ℕ} {B:CMatrix d} {ch:Output d}
    (depth:p.depth=0) (entry:StageEstimate p A o B ch) (child:MiddleEmpty d B (p.delta/64) ch):
    CorrectOutput A p.delta threeStageConstant o:=by
  obtain ⟨q,dim,dep,tol,acc,ok,mass,gap⟩:=child
  subst d
  obtain ⟨w,R,be,C,code,K,D,_,_,all⟩:=exists_positive_terminal_solver
  have pos:0<q.delta/64:=by have:=q.delta_positive;positivity
  have half:q.delta/64<1/2:=by linarith only [q.delta_half,q.delta_positive]
  obtain ⟨_,test,_,_,_,sys,post⟩:=all 1 (0:CMatrix 1) (q.delta/64) (by decide) (by simp) pos half
  let one:=decodeOutput 1 test.memory
  obtain ⟨L,quant⟩:=quantities_of_positive_terminal (by decide:0<1) pos half sys post
  obtain ⟨_,X,W⟩:=post.1 rfl
  have unit:projectorMass one=1:=by
    change (∑ i,‖basisProjector (decodeOutput 1 test.memory).eigenbasis (decodeOutput 1 test.memory).inverseEigenbasis i‖)=1
    rw [X,W];exact (scalar_child 0).2.1
  have hd:=q.delta_positive
  have hr:=q.radius_positive
  have hQ:0≤Q q:=by dsimp [Q,M];positivity
  have hn:0≤(q.n:ℝ):=Nat.cast_nonneg _
  have hL:(1:ℝ)≤q.L:=by exact_mod_cast q.level_positive
  have hl:Real.sqrt q.n≤Real.sqrt ((q.n:ℝ)*q.L):=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right hn hL)
  obtain ⟨limit,total⟩:=actual_accelerated_cutoff q acc
  have mid:StageEstimate q B ch (0:CMatrix 1) one:=by
    refine ⟨by have ord:=q.order;omega,fun hh=>by omega,fun _=>by simp only [one_pow];exact Nat.succ_le_of_lt (pow_pos (by have h:=q.order;omega : 0<q.n) _),(by rw [tol];exact child_output_of_correct ok),?_,?_⟩
    · rw [unit,mul_one]
      apply mass.trans (le_trans ?_ total)
      calc
        8*Q q*Real.sqrt q.n ≤ 8*Q q*Real.sqrt ((q.n:ℝ)*q.L):=by gcongr
        _ ≤ _:=by gcongr <;> norm_num
    · exact gap.trans (limit.trans (le_max_left _ _))
  exact correct_from_decoded_stages p q A B 0 o ch one depth dep tol entry mid (by decide) quant
end NLARootDepthOne
end
