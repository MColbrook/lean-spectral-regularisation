module

public import SpectralRegularisation.Implementation.RootTerminalTrialGeometryWork
public import SpectralRegularisation.Implementation.RootTerminalFirstReferenceBootstrapWork
public import SpectralRegularisation.Implementation.RootReferenceInverseDyadicWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootTerminalExecution NLARootTerminalPhase NLARootLiteralFirstSelection NLARootRecurrentSelector
  NLARootInstalledArrayViews NLARootFirstIndividualPencil NLARootTerminalDirection
open scoped Matrix.Norms.L2Operator

theorem weighted_trial_discriminant {p : Parameters} (B0 E F0 : CMatrix p.n) (a : MachineState)
    {Ab : ℕ} {weight z : ℂ} (nz : B0.charpoly.discr≠0)
    (ph : PhaseChoice p ⟨B0,E⟩ (F p.n a) F0 Ab weight z) :
    (B0+((p.radius:ℂ)*z) • F p.n a).charpoly.discr≠0 := by
  let u:=NLAIndividualMatrixVector.readVector p.n a.memory (a.indices 110014)
  let row:=NLAIndividualMatrixVector.readVector p.n a.memory (a.indices 110015)
  let v:=fun i=>star (row i)
  let g:=pencilDiscriminantPolynomial B0 u v
  have pos : 1≤p.n:=by have:=p.order;omega
  have eval (t : ℂ) : g.eval t=(B0+t • F p.n a).charpoly.discr:=by
    rw [show F p.n a=outerProduct u v from NLARootFirstIndividualUpdate.adjusted_outer u row]
    exact pencilDiscriminantPolynomial_eval pos B0 u v t
  obtain ⟨w,hw,maximal⟩:=NLACirclePhaseSampling.exists_polynomial_circle_max g p.radius p.radius_positive
  have upper:=NLAPolynomialCircleBounds.circle_bound_inside g p.radius ‖g.eval w‖ p.radius_positive maximal
    0 (by simpa using p.radius_positive.le)
  rw [eval 0,zero_smul,add_zero,eval w] at upper
  have nonzero:=norm_pos_iff.mp ((norm_pos_iff.mpr nz).trans_le upper)
  have hw' : ‖w/(p.radius:ℂ)‖=1:=by
    rw [norm_div,hw,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.radius_positive,div_self p.radius_positive.ne']
  have cancel : (p.radius:ℂ)*(w/(p.radius:ℂ))=w:=by field_simp [Complex.ofReal_ne_zero.mpr p.radius_positive.ne']
  have cmp:=ph.weighted _ hw'
  rw [cancel] at cmp
  intro zero
  rw [zero,zero_mul,norm_zero] at cmp
  exact (mul_pos (by norm_num : (0:ℝ)<9/10) (norm_pos_iff.mpr (mul_ne_zero nonzero (Complex.exp_ne_zero _)))).not_ge cmp

theorem installed_terminal_spectral_bounds {p : Parameters} {A : CMatrix p.n} {dir b s : MachineState}
    {δ : ℝ} {seed : Program} {z : ℂ} {i : Fin p.n}
    (h : Result p.n A δ seed p s) (d : Directions p.n s dir i) (normA : ‖A‖≤1)
    (done : TerminalReturn p A (B p.n dir) (((p.radius:ℂ)*z) • F p.n dir) b)
    (norms : InstalledNorms p b) :
    ‖physicalW p.n b‖≤(2:ℝ)^(referenceInverseBits p) ∧ (2:ℝ)^(referenceInverseBits p)≤H p ∧
    ∀ j k,j≠k → ((2:ℝ)^(referenceGapBits p))⁻¹≤‖physicalValues p.n b j-physicalValues p.n b k‖ := by
  obtain ⟨_,_,nb,discr,_⟩:=installed_terminal_bootstrap h d normA done
  let m:=done.materialized
  obtain ⟨w,scale⟩:=inverse_dyadic p _ _ _ _ m.left_inverse m.diagonalization m.injective nb.le discr.le (fun i=>(norms.columns i).1)
  have factor:=charpoly_of_diagonalization _ _ _ _ m.left_inverse m.diagonalization
  exact ⟨w,scale,(discriminant_gap_window p _ _ factor nb.le discr.le).2⟩
end NLARootTerminalContinuation
end
