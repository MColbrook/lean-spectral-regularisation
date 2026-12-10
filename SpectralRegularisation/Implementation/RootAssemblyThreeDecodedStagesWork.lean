module

public import SpectralRegularisation.Implementation.RootAssemblyDecodedStageEstimateWork
public import SpectralRegularisation.Implementation.RootAssemblyLiteralTerminalChildWork
public import SpectralRegularisation.Implementation.RootAssemblyFinalWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
namespace NLARootDepthTwo
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootAssemblyParameters NLARootAssemblyFinal
open scoped Matrix.Norms.L2Operator BigOperators

def threeStageConstant:ℝ :=
  (1572864*(2:ℝ)^89*2^89*2^36)*(8192*2^71)*(7+1/((563/75000:ℝ)/3)/Real.log 2)^3

/-- The two actual positive retained stage certificates and the terminal
certificate imply the complete original conditioning exponent for their
common parent matrix and decoded output. -/
theorem correct_from_decoded_stages (p q:Parameters) {d L:ℕ} (A:CMatrix p.n) (B:CMatrix q.n) (H:CMatrix d)
    (o:Output p.n) (c:Output q.n) (t:Output d) (dep:p.depth=0) (subdep:q.depth=1)
    (tol:q.delta=p.delta/64) (first:StageEstimate p A o B c) (second:StageEstimate q B c H t)
    (terminalOrder:0<d) (last:Quantities H (q.delta/64) t L):CorrectOutput A p.delta threeStageConstant o:=by
  let L0:ℝ:=paperLog p.n p.delta
  have lo:9≤paperLog p.n p.delta:=(paper_log_bounds p.order p.delta_positive p.delta_half).1
  have pLev:=level_at_most_paper p
  have qLev:q.L≤p.L+6:=next_level_le p first.child_size.le (by simpa only [←tol] using q.level_minimal)
  have tLev:L≤q.L+6:=next_level_le q second.child_size.le last.level_minimal
  have l0:(p.L:ℝ)≤L0:=by dsimp only [L0];exact_mod_cast pLev
  have l1:(q.L:ℝ)≤3*L0:=by dsimp only [L0];exact_mod_cast (show q.L≤3*paperLog p.n p.delta by omega)
  have l2:(L:ℝ)≤3*L0:=by dsimp only [L0];exact_mod_cast (show L≤3*paperLog p.n p.delta by omega)
  have a0:depthExponent p.depth=(947/1000:ℝ):=by simp [depthExponent,dep]
  have a1:depthExponent q.depth=(39/50:ℝ):=by simp [depthExponent,subdep]
  have e0:(5-depthExponent p.depth)/2=(4053/2000:ℝ):=by rw [a0];norm_num
  have e1:(5-depthExponent q.depth)/2=(211/100:ℝ):=by rw [a1];norm_num
  have g0:2-depthExponent p.depth/2=(3053/2000:ℝ):=by rw [a0];norm_num
  have g1:2-depthExponent q.depth/2=(161/100:ℝ):=by rw [a1];norm_num
  have d1:1/q.delta=64/p.delta:=by rw [tol];ring
  have d2:1/(q.delta/64)=4096/p.delta:=by rw [tol];ring
  have hd:=p.delta_positive
  have cpos:0≤projectorMass c:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have tpos:0≤projectorMass t:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have m0:=first.mass
  have m1:=second.mass
  rw [e0] at m0
  rw [e1,d1] at m1
  have ht0:=last.projector_sum
  have ht1:=last.inverse_spectral_gap
  have rpow3:(d:ℝ)*Real.sqrt d=(d:ℝ)^(3/2:ℝ):=by
    calc _ = (d:ℝ)^(1:ℝ)*(d:ℝ)^(1/2:ℝ):=by rw [Real.rpow_one,Real.sqrt_eq_rpow]
         _ = _:=by rw [←Real.rpow_add (by exact_mod_cast terminalOrder)];norm_num
  have m2:projectorMass t≤(2:ℝ)^36*(4096/p.delta)*Real.sqrt (3*L0)*(d:ℝ)^(3/2:ℝ):=by
    apply ht0.trans
    calc _ = (2:ℝ)^36*(1/(q.delta/64))*Real.sqrt L*((d:ℝ)*Real.sqrt d):=by ring
         _ ≤ _:=by rw [rpow3,d2];gcongr
  let Q0:ℝ:=(2:ℝ)^71*(1/p.delta)*Real.sqrt p.L*(p.n:ℝ)^(3053/2000:ℝ)
  let Q1:ℝ:=(2:ℝ)^71*(64/p.delta)*Real.sqrt q.L*(q.n:ℝ)^(161/100:ℝ)
  let X0:ℝ:=1048576*(p.n:ℝ)/p.delta
  let X1:ℝ:=1048576*(q.n:ℝ)/q.delta
  have j0:=first.gap
  have j1:=second.gap
  rw [g0] at j0
  rw [g1,d1] at j1
  have gapT:inverseGap H t≤(2:ℝ)^71*(4096/p.delta)*Real.sqrt (3*L0)*(d:ℝ):=by
    apply ht1.trans
    calc _ = (2:ℝ)^33*(1/(q.delta/64))*Real.sqrt L*(d:ℝ):=by ring
         _ ≤ _:=by rw [d2];gcongr <;> norm_num
  have cross0:X0≤(2:ℝ)^71*(1/p.delta)*(p.n:ℝ):=by
    dsimp [X0];calc _ = (2:ℝ)^20*(1/p.delta)*(p.n:ℝ):=by ring
                     _ ≤ _:=by gcongr <;> norm_num
  have cross1:X1≤(2:ℝ)^71*(64/p.delta)*(q.n:ℝ):=by
    dsimp [X1];calc _ = (2:ℝ)^20*(1/q.delta)*(q.n:ℝ):=by ring
                     _ ≤ _:=by rw [d1];gcongr <;> norm_num
  let M:=A+o.perturbation
  have row:M-A=o.perturbation:=by dsimp [M];abel
  have ans:=correct_output_from_three_levels p.order A M o.eigenbasis o.inverseEigenbasis o.eigenvalues p.delta hd p.delta_half
    (row.symm ▸ first.output.perturbation) first.output.simple first.output.rightInverse first.output.leftInverse first.output.factorization
    (q.n:ℝ) (d:ℝ) (2^89) (2^89) (2^36) (2^71) (projectorMass c) (projectorMass t) Q0 Q1 X0 X1 (inverseGap B c) (inverseGap H t)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) (by positivity) (by positivity) (by positivity)
    (by simpa using real_child_power (by decide:0<1000) (first.zero_dimension dep))
    (by simpa using real_child_power (by decide:0<50) (second.one_dimension subdep))
    (m0.trans (by change _≤(2:ℝ)^89*(1/p.delta)*L0*(p.n:ℝ)^(4053/2000:ℝ)*projectorMass c;gcongr))
    (m1.trans (by change _≤(2:ℝ)^89*(64/p.delta)*(3*L0)*(q.n:ℝ)^(211/100:ℝ)*projectorMass t;gcongr))
    m2 (by dsimp [Q0];gcongr) (by dsimp [Q1];gcongr) cross0 cross1 gapT j1
    (fun i j h=> (pair_inverse_at_most_gap p.order first.output i j h).trans j0)
  change CorrectOutput A p.delta threeStageConstant ⟨M-A,o.eigenvalues,o.eigenbasis,o.inverseEigenbasis⟩ at ans
  rwa [row] at ans
end NLARootDepthTwo
end
