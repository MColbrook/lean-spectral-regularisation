module

public import SpectralRegularisation.Implementation.RootAssemblyThreeDecodedStagesWork
public import SpectralRegularisation.Implementation.RootAssemblyPositiveTerminalQuantitiesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
namespace NLARootDepthTwo
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootAssemblyFinal NLARootAssemblyParameters
open scoped BigOperators Matrix.Norms.L2Operator

/-- When the first retained reduction has order one its projector mass is one and
its reciprocal gap is zero. The scalar is used only as a child, never as a
matrix on which the positive-spectral-gap conclusion is requested. -/
theorem correct_from_scalar_middle (p:Parameters) (A:CMatrix p.n) (o:Output p.n) (B:CMatrix 1) (c:Output 1)
    (dep:p.depth=0) (first:StageEstimate p A o B c) (scalar:ChildOutput B (p.delta/64) c)
    (post:Post 1 B (p.delta/64) c):CorrectOutput A p.delta threeStageConstant o:=by
  obtain ⟨_,X,W⟩:=post.1 rfl
  have mass:projectorMass c=1:=by
    change (∑ i,‖basisProjector c.eigenbasis c.inverseEigenbasis i‖)=1
    rw [X,W];exact (scalar_child 0).2.1
  have gap:inverseGap B c=0:=by
    change 1/spectralGap (B+c.perturbation)=0
    rw [spectralGap_eq_pairwise_inf _ _ _ _ scalar.leftInverse scalar.factorization scalar.simple]
    have empty:{r:ℝ|∃ i j:Fin 1,i≠j ∧ r=‖c.eigenvalues i-c.eigenvalues j‖}=∅:=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro r ⟨i,j,ne,_⟩;exact ne (Subsingleton.elim _ _)
    simp [empty]
  let L0:ℝ:=paperLog p.n p.delta
  have hL:(1:ℝ)≤L0:=by dsimp [L0];exact_mod_cast (show 1≤paperLog p.n p.delta by have :=(paper_log_bounds p.order p.delta_positive p.delta_half).1;omega)
  have lv:(p.L:ℝ)≤L0:=by dsimp [L0];exact_mod_cast level_at_most_paper p
  have hδ:=p.delta_positive
  have d64:(1:ℝ)≤64/p.delta:=(le_div_iff₀ hδ).mpr (by linarith only [p.delta_half])
  have d4096:(1:ℝ)≤4096/p.delta:=(le_div_iff₀ hδ).mpr (by linarith only [p.delta_half])
  have level:(1:ℝ)≤3*L0:=by linarith
  have levelS:(1:ℝ)≤Real.sqrt (3*L0):=by simpa using Real.sqrt_le_sqrt level
  have e:(5-depthExponent p.depth)/2=(4053/2000:ℝ):=by norm_num [dep,depthExponent]
  have g:2-depthExponent p.depth/2=(3053/2000:ℝ):=by norm_num [dep,depthExponent]
  have first_mass:=first.mass
  have first_gap:=first.gap
  rw [e,mass] at first_mass
  rw [g,gap] at first_gap
  let Q:ℝ:=(2:ℝ)^71*(1/p.delta)*Real.sqrt p.L*(p.n:ℝ)^(3053/2000:ℝ)
  let cross:ℝ:=1048576*(p.n:ℝ)/p.delta
  have present:cross≤(2:ℝ)^71*(1/p.delta)*(p.n:ℝ):=by
    dsimp [cross];calc _ = (2:ℝ)^20*(1/p.delta)*(p.n:ℝ):=by ring
                       _ ≤ _:=by gcongr <;> norm_num
  let M:=A+o.perturbation
  have err:M-A=o.perturbation:=by dsimp [M];abel
  have mid:(1:ℝ)≤(2:ℝ)^89*(64/p.delta)*(3*L0)*(1:ℝ)^(211/100:ℝ)*1:=by
    rw [Real.one_rpow,mul_one,mul_one]
    calc (1:ℝ)=1*1*1:=by norm_num
         _ ≤ _:=by gcongr <;> norm_num
  have term:(1:ℝ)≤(2:ℝ)^36*(4096/p.delta)*Real.sqrt (3*L0)*(1:ℝ)^(3/2:ℝ):=by
    rw [Real.one_rpow,mul_one]
    calc (1:ℝ)=1*1*1:=by norm_num
         _ ≤ _:=by gcongr <;> norm_num
  have dim:(1:ℝ)≤(p.n:ℝ)^(947/1000:ℝ):=by
    simpa using real_child_power (by decide:0<1000) (first.zero_dimension dep)
  have ans:=correct_output_from_three_levels p.order A M o.eigenbasis o.inverseEigenbasis o.eigenvalues p.delta hδ p.delta_half
    (err.symm ▸ first.output.perturbation) first.output.simple first.output.rightInverse first.output.leftInverse first.output.factorization
    1 1 (2^89) (2^89) (2^36) (2^71) 1 1 Q 0 cross 0 0 0 (by norm_num) (by norm_num)
    (by positivity) (by positivity) (by positivity) (by positivity) dim (by simp)
    (first_mass.trans (by change _≤(2:ℝ)^89*(1/p.delta)*L0*(p.n:ℝ)^(4053/2000:ℝ)*1;gcongr))
    mid term (by dsimp [Q];gcongr) (by positivity) present (by positivity) (by positivity) (by norm_num)
    (fun i j h=>(pair_inverse_at_most_gap p.order first.output i j h).trans first_gap)
  change CorrectOutput A p.delta threeStageConstant ⟨M-A,o.eigenvalues,o.eigenbasis,o.inverseEigenbasis⟩ at ans
  rwa [err] at ans
end NLARootDepthTwo
end
