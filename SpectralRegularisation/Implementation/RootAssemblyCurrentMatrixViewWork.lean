module

public import SpectralRegularisation.Implementation.RootIndividualRoundClassifiedStretchWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionDataWork
public import SpectralRegularisation.Implementation.RootInstalledArrayViewsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootTerminalContinuation NLARootLiteralFirstSelection
open scoped Matrix.Norms.L2Operator
/-- The post-scan arrays seen by the ordinary child routine carry the same
inverse pair, input error and eigenvalues as the accepted round ledger. -/
theorem current_assembly_matrix {p:Parameters} {A base:CMatrix p.n} {j:ℕ}
    {b r f:MachineState} (h:RoundObservation p A base j b r f):
    f.indices 120001+2*(p.n*p.n)≤f.indices 31 ∧
    ‖matrix p.n f 120001-A‖<p.delta/3 ∧
    matrix p.n f 120002*matrix p.n f 120003=1 ∧ matrix p.n f 120003*matrix p.n f 120002=1 ∧
    matrix p.n f 120001=matrix p.n f 120002*diagonal (nodes p.n f)*matrix p.n f 120003 ∧
    matrix p.n f 120002=physicalX p.n f ∧ matrix p.n f 120003=physicalW p.n f ∧ nodes p.n f=physicalValues p.n f:=by
  obtain ⟨B,_,X,W,V⟩:=read_after_selector h.frame h.live
  have span:= (frame_spans h.frame h.live).current
  have close:= (terminal_ledger_window h.seed h.ledger).2.1
  have bw:matrix p.n f 120001=physicalB p.n f:=NLARootInstalledArrayViews.matrix_words f _ _
  have xw:matrix p.n f 120002=physicalX p.n f:=NLARootInstalledArrayViews.matrix_words f _ _
  have ww:matrix p.n f 120003=physicalW p.n f:=NLARootInstalledArrayViews.matrix_words f _ _
  have vv:nodes p.n f=physicalValues p.n f:=NLARootInstalledArrayViews.node_words f _
  refine ⟨by simpa only [Nat.mul_assoc] using span,?_,?_,?_,?_,xw,ww,vv⟩
  · simpa only [bw,B] using close
  · simpa only [xw,ww,X,W] using h.right_inverse
  · simpa only [xw,ww,X,W] using h.left_inverse
  · simpa only [bw,xw,ww,vv,B,X,W,V] using h.diagonalization
end NLARootIndividualReference
end
