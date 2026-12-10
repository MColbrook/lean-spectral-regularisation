module

public import SpectralRegularisation.Implementation.RootIndividualRoundSpectralGapWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialInitializerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.ReferenceStarter
open Matrix WithLp DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootTerminalContinuation NLARootOldPoleReferenceDistance NLARootOldPoleInitialGeometry NLARootOldPoleInitialBounds
  NLARootOldPoleDiscriminant NLARootOldPoleDirections NLARootOldPoleFrobenius
open scoped Matrix.Norms.L2Operator

theorem checkpoint_discriminant_floor {p:Parameters} {A base:CMatrix p.n} {j:ℕ} {s ready f:MachineState}
    (obs:RoundObservation p A base j s ready f):16*G0 p≤‖(physicalB p.n s).charpoly.discr‖:=by
  have sg:16*G0 p≤‖base.charpoly.discr‖:=by
    have h:=obs.seed.discriminant
    unfold G0
    change _ ≤ _ at h
    linarith only [h]
  have seedP:0<‖base.charpoly.discr‖:=lt_of_lt_of_le (mul_pos (by norm_num) (G0_positive p)) sg
  have newP:0<‖(physicalB p.n s).charpoly.discr‖:=(G0_positive p).trans (terminal_ledger_window obs.seed obs.ledger).2.2.2.1
  have non:0≤nu p:=by dsimp [nu];positivity
  have charge:0≤nu p*frobeniusSquared (physicalE p.n s):=mul_nonneg non (frobeniusSquared_nonneg _)
  have gain:=obs.ledger.gain
  change Real.log ‖base.charpoly.discr‖+(j:ℝ)≤Real.log ‖(physicalB p.n s).charpoly.discr‖-nu p*frobeniusSquared (physicalE p.n s) at gain
  exact sg.trans ((Real.log_le_log_iff seedP newP).mp (by linarith only [gain,charge,Nat.cast_nonneg j (α:=ℝ)]))

theorem observed_starter_geometry {p:Parameters} {A base:CMatrix p.n} {j:ℕ} {s ready f:MachineState}
    (obs:RoundObservation p A base j s ready f):
    let B:=physicalB p.n s
    let X:=physicalX p.n s
    let W:=physicalW p.n s
    let newB:=initialMatrix B X W p.L p.delta p.radius
    frob (newB-B)≤eta p ∧ ‖newB‖≤2 ∧
      (1-1/(500*(p.n:ℝ)^3))*‖B.charpoly.discr‖≤‖newB.charpoly.discr‖ ∧
      8*G0 p≤‖newB.charpoly.discr‖ ∧ newB.charpoly.Separable:=by
  intro B X W newB
  let sigma:=updateScale p.n p.L p.delta p.radius
  let u:=rightDirection X (fieldScale X)
  let v:=leftDirection W (fieldScale W)
  have n1:1≤p.n:=by have :=p.order;omega
  have hu:=right_norm_le_one n1 X
  have hv:=left_norm_le_one n1 W
  have hMin:0<min p.radius (eta p):=lt_min p.radius_positive (eta_positive p)
  have sg:=G0_positive p
  have hS:0<sigma:=starter_scale_positive p.n n1 _ _ hMin sg
  have limit:sigma≤eta p:=(starter_scale_le_h p.n n1 _ _ hMin.le).trans (min_le_right _ _)
  have tiny:=eta_le_delta_div p.n p.L p.delta n1 p.level_positive p.delta_positive.le
  change eta p≤p.delta/(2:ℝ)^30 at tiny
  have hOne:min p.radius (eta p)<1:=by have :=min_le_right p.radius (eta p);linarith only [this,tiny,p.delta_half]
  have hOuter:frob (outerProduct u v)≤1:=by rw [frob_outer];simpa using mul_le_mul hu hv (norm_nonneg _) (by norm_num:(0:ℝ)≤1)
  have move:frob (newB-B)≤eta p:=by
    change frob (B+(sigma:ℂ) • outerProduct u v-B)≤_
    rw [add_sub_cancel_left,frob_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hS]
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hOuter hS.le).trans (by simpa only [mul_one] using limit)
  have near:= (terminal_ledger_window obs.seed obs.ledger).2.1
  have oldNorm:‖B‖≤‖B-A‖+‖A‖:=by simpa using norm_add_le (B-A) A
  have newNorm:‖newB‖≤‖newB-B‖+‖B‖:=by simpa using norm_add_le (newB-B) B
  have op:=(operator_le_frob _).trans move
  have norm:‖newB‖≤2:=by change ‖B-A‖<_ at near;linarith only [near,oldNorm,newNorm,op,obs.seed.input_bound,tiny,p.delta_half]
  have stronger:=checkpoint_discriminant_floor obs
  have g0:G0 p≤‖B.charpoly.discr‖:=by change 16*G0 p≤‖B.charpoly.discr‖ at stronger;linarith
  have keep:(1-1/(500*(p.n:ℝ)^3))*‖B.charpoly.discr‖≤‖newB.charpoly.discr‖:=
    starter_discriminant_retention p.order B u v obs.ledger.norm hu hv _ _ hMin hOne sg g0
  have lower:=retention_preserves_G0 p.n p.order (G0 p) _ _ sg stronger keep
  exact ⟨move,norm,keep,lower,separable_of_discr_lower n1 newB (G0 p) sg (by linarith only [sg,lower])⟩
end NLARootBatch.ReferenceStarter
end
