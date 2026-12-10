module

public import SpectralRegularisation.Implementation.RootTerminalInductiveLedgerWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentTrialBootstrapWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentNumericalWindowWork
public import SpectralRegularisation.Implementation.RootTerminalRecurrentReferenceSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootTerminalExecution NLARootTerminalPhase NLARootLiteralFirstSelection NLARootRecurrentSelector
  NLARootInstalledArrayViews NLARootFirstIndividualPencil NLARootTerminalDirection
  NLAIndividualCoordinateAdjustment NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator

theorem loop_basis {p : Parameters} {A base trial proxy : CMatrix p.n} {k : ℕ} {b scan : MachineState}
    (seed : TerminalSeed p A base) (h : TerminalLedger p base k ⟨physicalB p.n b,physicalE p.n b⟩)
    (m : Materialized p trial proxy b) (spans : StoredSpans p.n b.indices) (frame : Frame b scan) :
    TerminalBasis p.n scan := by
  obtain ⟨cb,_,cx,cw,cv⟩:=read_after_selector frame spans
  have B0 : matrix p.n scan 120001=physicalB p.n b:=(matrix_words scan (scan.indices 120001) p.n).trans cb
  have X0 : matrix p.n scan 120002=physicalX p.n b:=(matrix_words scan (scan.indices 120002) p.n).trans cx
  have W0 : matrix p.n scan 120003=physicalW p.n b:=(matrix_words scan (scan.indices 120003) p.n).trans cw
  have V0 : nodes p.n scan=physicalValues p.n b:=cv
  refine ⟨frame_spans frame spans,?_,?_,?_,?_,?_,?_⟩
  · rw [X0,W0];exact m.right_inverse
  · rw [W0,X0];exact m.left_inverse
  · rw [B0,X0,W0,V0];exact m.diagonalization
  · rw [V0];exact m.injective
  · rw [B0];exact m.simple
  · intro j
    rw [V0]
    have root:=(isRoot_of_diagonalization_iff _ _ _ _ m.left_inverse m.diagonalization _).2 ⟨j,rfl⟩
    exact (NLASpectralBounds.charpoly_root_norm_le_matrix_norm _ _ root).trans h.norm

theorem loop_spectral_bounds {p : Parameters} {A base trial proxy : CMatrix p.n} {k : ℕ} {b : MachineState}
    (seed : TerminalSeed p A base) (h : TerminalLedger p base k ⟨physicalB p.n b,physicalE p.n b⟩)
    (m : Materialized p trial proxy b) (norms : InstalledNorms p b) :
    ‖physicalW p.n b‖≤(2:ℝ)^(referenceInverseBits p) ∧ (2:ℝ)^(referenceInverseBits p)≤H p ∧
    ∀ j k,j≠k → ((2:ℝ)^(referenceGapBits p))⁻¹≤‖physicalValues p.n b j-physicalValues p.n b k‖ := by
  obtain ⟨_,_,nb,discr,_⟩:=terminal_ledger_window seed h
  obtain ⟨w,scale⟩:=inverse_dyadic p _ _ _ _ m.left_inverse m.diagonalization m.injective nb.le discr.le (fun i=>(norms.columns i).1)
  have factor:=charpoly_of_diagonalization _ _ _ _ m.left_inverse m.diagonalization
  exact ⟨w,scale,(discriminant_gap_window p _ _ factor nb.le discr.le).2⟩

theorem loop_numeric_window {p : Parameters} {A base trial proxy : CMatrix p.n} {k : ℕ} {b scan : MachineState}
    (seed : TerminalSeed p A base) (h : TerminalLedger p base k ⟨physicalB p.n b,physicalE p.n b⟩)
    (m : Materialized p trial proxy b) (spans : StoredSpans p.n b.indices)
    (norms : InstalledNorms p b) (frame : Frame b scan) :
    (H p)⁻¹≤p.radius*(threshold (matrix p.n scan 120002) (matrix p.n scan 120003))^2*
      (((2:ℝ)^(referenceGapBits p))⁻¹)^(p.n-1)/(4:ℝ)^(p.n-1) := by
  obtain ⟨_,_,nb,disc,_⟩:=terminal_ledger_window seed h
  have inv:=normalized_inverse_norm p _ _ _ _ m.left_inverse m.diagonalization m.injective nb.le disc.le (fun i=>(norms.columns i).1)
  have x : ‖physicalX p.n b‖≤(p.n:ℝ):=by
    apply (operator_le_frob _).trans
    unfold NLARootLocalStagePotential.frob
    change Real.sqrt (DeterministicSpectralRegularisation.frobeniusSquared (physicalX p.n b))≤(p.n:ℝ)
    simpa only [mul_one] using NLASourceDiagonalisationAccuracy.frobenius_le_dimension_mul_columns
      (by have:=p.order;omega : 1≤p.n) (physicalX p.n b) 1 (by norm_num) (fun i=>(norms.columns i).2)
  have floor:=repeated_actual_threshold p _ _ x inv
  obtain ⟨_,_,xe,we,_⟩:=read_after_selector frame spans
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
#print axioms loop_basis
#print axioms loop_spectral_bounds
#print axioms loop_numeric_window
end NLARootTerminalContinuation
end
