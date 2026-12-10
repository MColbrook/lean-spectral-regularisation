module

public import SpectralRegularisation.Implementation.RootBatchChosenPhaseSimpleWork
public import SpectralRegularisation.Implementation.RootAssemblyGrowingRadialDenominatorWork
public import SpectralRegularisation.Implementation.RootAssemblyLoggedBatchMotionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference NLARootBatch.PricedIteration NLARootBatch.ReferenceStarter NLARootBatch.Gather
open scoped Matrix.Norms.L2Operator
theorem chosen_record_spectral_step {p:Parameters}(X W B E next:CMatrix p.n)(node:Fin p.n→ℂ)(s:MachineState)(k:ℕ)(Ab:ℕ)(c t:ℂ)
    (phase:PhaseChoice p ⟨B,E⟩ (actualDirection X W s) (nominalDirection p.n s) Ab c t)
    (updated:next=B+((p.radius:ℂ)*t) • actualDirection X W s)(nz:B.charpoly.discr≠0)
    (un:‖termLeft X (inputTerm p.n s)‖≤1)(vn:‖nominalRight (inputTerm p.n s)‖≤1/2)
    (close:‖nominalRight (inputTerm p.n s)-termRight W (inputTerm p.n s)‖≤signEps p.n p.L)
    (bounded:frob E≤p.delta)(direction:frob (nominalDirection p.n s)≤1)(price:(Ab:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget c)
    (floor:∀i,((2:ℝ)^(starterEvaluationBits p+k*(60*p.L)))⁻¹≤‖B.charpoly.eval (node i)‖)
    (actual:∀i,‖B.charpoly.eval (node i)‖/(65536*(p.n:ℝ)*(2*(p.n:ℝ)+64*Ab))≤‖next.charpoly.eval (node i)‖):
    next.charpoly.discr≠0 ∧ ‖next-B‖≤2*p.radius ∧ ∀i,((2:ℝ)^(starterEvaluationBits p+(k+1)*(60*p.L)))⁻¹≤‖next.charpoly.eval (node i)‖:=by
  have dn:=chosen_radial_denominator p E (nominalDirection p.n s) c Ab bounded direction phase.close price
  have pos:0<65536*(p.n:ℝ)*(2*(p.n:ℝ)+64*Ab):=by
    have dim:(0:ℝ)<p.n:=by exact_mod_cast (show 0<p.n by have:=p.order;omega)
    positivity
  refine ⟨?_,logged_update_motion p B E X W next s Ab c t phase updated un vn close,?_⟩
  · rw [updated];exact selected_phase_nonsingular p B E (nominalDirection p.n s) _ _ Ab c t nz phase
  · intro i
    have cut:= (div_le_div_iff_of_pos_left (by positivity:0<((2:ℝ)^(starterEvaluationBits p+k*(60*p.L)))⁻¹) (by positivity:(0:ℝ)<2^(60*p.L)) pos).mpr dn
    have byDen:((2:ℝ)^(starterEvaluationBits p+k*(60*p.L)))⁻¹/(65536*(p.n:ℝ)*(2*(p.n:ℝ)+64*Ab))≤‖next.charpoly.eval (node i)‖:=
      (div_le_div_of_nonneg_right (floor i) pos.le).trans (actual i)
    rw [Nat.succ_mul,←Nat.add_assoc,pow_add,_root_.mul_inv_rev]
    simpa only [div_eq_mul_inv,mul_comm] using cut.trans byDen
end NLARootBatch.Log.Pack
end
