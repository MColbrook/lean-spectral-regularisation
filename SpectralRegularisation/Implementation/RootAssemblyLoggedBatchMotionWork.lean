module

public import SpectralRegularisation.Implementation.RootBatchPencilLoggedPhaseWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialLogNumericsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.PricedIteration
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootBatch.Gather NLARootBatch.Log
open scoped Matrix.Norms.L2Operator InnerProduct

/-- The actual pending-matrix motion required by the priced body follows
from its returned phase and the same normalized signed reference vectors. -/
theorem logged_update_motion (p : Parameters) (B E X W F : CMatrix p.n) (s : MachineState)
    (A : ℕ) (c z : ℂ) (phase : PhaseChoice p ⟨B,E⟩ (actualDirection X W s) (nominalDirection p.n s) A c z)
    (out : F=B+((p.radius:ℂ)*z) • actualDirection X W s)
    (un : ‖termLeft X (inputTerm p.n s)‖≤1) (vn : ‖nominalRight (inputTerm p.n s)‖≤1/2)
    (close : ‖nominalRight (inputTerm p.n s)-termRight W (inputTerm p.n s)‖≤signEps p.n p.L) :
    ‖F-B‖≤2*p.radius := by
  let ru := termLeft X (inputTerm p.n s)
  let rv := termRight W (inputTerm p.n s)
  let nominal := nominalRight (inputTerm p.n s)
  have eps := (signEps_scale p.n p.L (by have := p.order;omega)).2
  have diff : ‖rv‖-‖nominal‖≤‖nominal-rv‖ := by simpa only [norm_sub_rev rv] using norm_sub_norm_le rv nominal
  have normV : ‖rv‖≤1 := by change ‖nominal‖≤1/2 at vn; change ‖nominal-rv‖≤_ at close; linarith only [diff,close,eps,vn]
  have small : frob (actualDirection X W s)≤1 := by
    change frob (outerProduct (fun i=>ru i) (fun i=>rv i))≤1
    rw [frob_outer]
    exact (mul_le_mul un normV (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have phaseBound := phase_radius_square p ⟨B,E⟩ (actualDirection X W s) (nominalDirection p.n s) A c z phase
  have z2 : ‖z‖≤2 := by nlinarith only [phaseBound,norm_nonneg z]
  have rad : ‖(p.radius:ℂ)‖=p.radius := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.radius_positive]
  rw [out,add_sub_cancel_left]
  apply (operator_le_frob _).trans
  rw [frob_smul,norm_mul,rad]
  calc
    _ ≤ (p.radius*2)*1 := mul_le_mul (mul_le_mul_of_nonneg_left z2 p.radius_positive.le) small (frob_nonneg _) (mul_nonneg p.radius_positive.le (by norm_num))
    _ = _ := by ring
end NLARootBatch.PricedIteration
end
