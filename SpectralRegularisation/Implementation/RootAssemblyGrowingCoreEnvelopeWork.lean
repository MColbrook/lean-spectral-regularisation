module

public import SpectralRegularisation.Implementation.RootAssemblyObservedStarterNormsWork
public import SpectralRegularisation.Implementation.RootAssemblyGrowingPaperMarginWork
public import SpectralRegularisation.Implementation.RootAssemblyGrowingCoordinatesCoreWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

theorem growing_core_within_paper_H {p:Parameters} {A base:CMatrix p.n} {j r l:ℕ} {s ready raw:MachineState}
    (obs:RoundObservation p A base j s ready raw) (flag:raw.indices 114016=2) (B:CMatrix p.n) (norm:‖B‖≤2)
    (F:Matrix (Fin r) (Fin l) ℂ)
    (core:‖F‖≤4*‖physicalW p.n s*(B-physicalB p.n s)*physicalX p.n s‖):
    ‖F‖≤H p:=by
  let e:=sourceExponent p.n p.L
  let K:ℝ:=(2:ℝ)^e
  obtain ⟨x,w⟩:=observed_basis_norms obs flag
  have pert:‖B-physicalB p.n s‖≤4:=(norm_sub_le ..).trans (by linarith only [norm,obs.ledger.norm])
  have est:‖physicalW p.n s*(B-physicalB p.n s)*physicalX p.n s‖≤K*4*K:=by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    have h:‖physicalW p.n s*(B-physicalB p.n s)‖≤K*4:=(Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul w pert (norm_nonneg _) (by positivity))
    exact mul_le_mul h x (norm_nonneg _) (by dsimp [K];positivity)
  have room:= (paper_radial_exponents p.n p.L p.order p.level_positive).2
  have cap:(2:ℝ)^(4+2*e)≤H p:=pow_le_pow_right₀ (by norm_num) room
  apply core.trans ((mul_le_mul_of_nonneg_left est (by norm_num)).trans ?_)
  apply le_trans _ cap
  dsimp only [K]
  rw [pow_add,Nat.mul_comm 2 e,pow_mul]
  ring_nf <;> exact le_rfl
end NLARootBatch.ReferenceStarter
end
