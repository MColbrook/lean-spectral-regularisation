module

public import SpectralRegularisation.Implementation.RootAssemblyObservedStarterNormsWork
public import SpectralRegularisation.Implementation.RootAssemblyStarterPaperExponentWork
public import SpectralRegularisation.Implementation.RootIndividualRoundSpectralGapWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialInitializerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.ReferenceStarter
open Matrix Polynomial DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootBatch.ReferencePrecision NLARootOldPoleInitialGeometry NLARootOldPoleReferenceDistance
  NLARootOldPoleDirections NLARootOldPoleFrobenius NLARootOldPoleDiscriminant NLARootOldPoleScaleLower
  NLARootOldPoleRadiusDyadic NLARootOldPoleDyadicScale NLARootOldPoleSeparation NLARootOldPoleRootGap
open scoped BigOperators Matrix.Norms.L2Operator

def starterEvaluationBits (p:Parameters):ℕ:=
  let n:=p.n
  let L:=p.L
  let d:=n*(n-1)
  (42+5*L+(L*d+4)+10+13*L+3*d)+2*(3*L+2*(sourceExponent n L)+1)+oldGapExponent p*(n-1)

/-- Initial absolute evaluation lower bound before the repeated radial
retention losses. No exponent proportional to the final H is paid here. -/
theorem observed_initial_evaluations {p:Parameters} {A base:CMatrix p.n} {j:ℕ} {s ready f:MachineState}
    (obs:RoundObservation p A base j s ready f) (flag:f.indices 114016=2) (i:Fin p.n):
    ((2:ℝ)^starterEvaluationBits p)⁻¹≤
      ‖(initialMatrix (physicalB p.n s) (physicalX p.n s) (physicalW p.n s) p.L p.delta p.radius).charpoly.eval (physicalValues p.n s i)‖:=by
  let n:=p.n
  let L:=p.L
  let B:=physicalB p.n s
  let X:=physicalX p.n s
  let W:=physicalW p.n s
  let poles:=physicalValues p.n s
  let d:=n*(n-1)
  let g:=oldGapExponent p
  let e:=3*L+2*(sourceExponent n L)+1
  let h:=42+5*L+(L*d+4)+10+13*L+3*d
  let sigma:=updateScale n L p.delta p.radius
  have n1:1≤n:=by have:=p.order;change 2≤n at this;omega
  have dn:=(level_floors p).1
  have d1:p.delta≤1:=by linarith only [p.delta_half]
  have r1:p.radius≤1:=by linarith only [radius_small p,p.delta_half]
  have boundR:=minimum_lower p.delta p.radius n1 p.level_positive (paperM_bounds p).1 p.delta_positive d1 p.level_cover p.radius_positive r1 p.radius_next
  have dg:=gap_G0_dyadic p.delta p.delta_positive p.level_cover n1
  have low:((2:ℝ)^h)⁻¹≤sigma:=starter_scale_dyadic n1 dn _ _ boundR dg
  obtain ⟨xnorm,wnorm⟩:=observed_basis_norms obs flag
  have alpha:((2:ℝ)^e)⁻¹≤fieldScale X:=field_scale_dyadic n1 dn X xnorm
  have beta:((2:ℝ)^e)⁻¹≤fieldScale W:=field_scale_dyadic n1 dn W wnorm
  have ds:=round_derivative_scale obs i
  have hd:=NLARootOldPoleEnvelopeAlgebra.pow_lower_dyadic (((2:ℝ)^g)⁻¹) g (n-1) le_rfl
  have ab:=NLARootOldPoleEnvelopeAlgebra.mul_lower_dyadic sigma (fieldScale X) h e low alpha
  have abc:=NLARootOldPoleEnvelopeAlgebra.mul_lower_dyadic (sigma*fieldScale X) (fieldScale W) (h+e) e ab beta
  have all:=NLARootOldPoleEnvelopeAlgebra.mul_lower_dyadic (sigma*fieldScale X*fieldScale W)
    ‖B.charpoly.derivative.eval (poles i)‖ (h+e+e) (g*(n-1)) abc (hd.trans ds)
  have value:=old_pole_eval_norm B X W poles obs.right_inverse obs.left_inverse obs.diagonalization
    (fieldScale X) (fieldScale W) sigma (field_scale_positive n1 X).le (field_scale_positive n1 W).le
    ((by positivity:(0:ℝ)≤((2:ℝ)^h)⁻¹).trans low) i
  change ((2:ℝ)^(h+2*e+g*(n-1)))⁻¹≤_
  rw [show h+2*e+g*(n-1)=h+e+e+g*(n-1) by omega]
  exact all.trans_eq value.symm
end NLARootBatch.ReferenceStarter
end
