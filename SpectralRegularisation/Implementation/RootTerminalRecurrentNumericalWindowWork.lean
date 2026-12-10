module

public import SpectralRegularisation.Implementation.RootRepeatedPoleEnvelopeWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentSpectralBoundsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootTerminalExecution NLARootTerminalPhase NLARootLiteralFirstSelection NLARootRecurrentSelector
  NLARootInstalledArrayViews NLARootFirstIndividualPencil NLARootTerminalDirection
  NLAIndividualCoordinateAdjustment
open scoped Matrix.Norms.L2Operator

theorem terminal_numeric_pole_window {p : Parameters} {A : CMatrix p.n} {dir b r scan s : MachineState}
    {δ : ℝ} {seed : Program} {z : ℂ} {i : Fin p.n}
    (h : Result p.n A δ seed p s) (d : Directions p.n s dir i) (normA : ‖A‖≤1)
    (done : TerminalRescan p A (B p.n dir) (((p.radius:ℂ)*z) • F p.n dir) b r scan)
    (norms : InstalledNorms p b) (frame : Frame b scan) :
    (H p)⁻¹≤p.radius*(threshold (matrix p.n scan 120002) (matrix p.n scan 120003))^2*
      (((2:ℝ)^(referenceGapBits p))⁻¹)^(p.n-1)/(4:ℝ)^(p.n-1) := by
  let m:=done.installed.materialized
  obtain ⟨_,_,nb,disc,_⟩:=installed_terminal_bootstrap h d normA done.installed
  have inv:=normalized_inverse_norm p _ _ _ _ m.left_inverse m.diagonalization m.injective nb.le disc.le (fun i=>(norms.columns i).1)
  have x : ‖physicalX p.n b‖≤(p.n:ℝ):=by
    apply (operator_le_frob _).trans
    unfold NLARootLocalStagePotential.frob
    change Real.sqrt (DeterministicSpectralRegularisation.frobeniusSquared (physicalX p.n b))≤(p.n:ℝ)
    simpa only [mul_one] using NLASourceDiagonalisationAccuracy.frobenius_le_dimension_mul_columns
      (by have:=p.order;omega : 1≤p.n) (physicalX p.n b) 1 (by norm_num) (fun i=>(norms.columns i).2)
  have floor:=repeated_actual_threshold p _ _ x inv
  obtain ⟨_,_,xe,we,_⟩:=read_after_selector frame done.installed.spans
  have px : matrix p.n scan 120002=physicalX p.n b:=(matrix_words scan (scan.indices 120002) p.n).trans xe
  have pw : matrix p.n scan 120003=physicalW p.n b:=(matrix_words scan (scan.indices 120003) p.n).trans we
  rw [px,pw]
  let th:=threshold (physicalX p.n b) (physicalW p.n b)
  let dist:=p.radius*th^2*(((2:ℝ)^(referenceGapBits p))⁻¹)^(p.n-1)/(4:ℝ)^(p.n-1)
  have hp : 0<th:=threshold_positive (by have:=p.order;omega) _ _
  have dp : 0<dist:=by dsimp only [dist];have:=p.radius_positive;positivity
  have hi:=repeated_pole_envelope p th dist floor le_rfl
  change (H p)⁻¹≤dist
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr dp) hi
end NLARootTerminalContinuation
end
