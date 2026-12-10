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

theorem observed_starter_pole_distances {p:Parameters} {A base:CMatrix p.n} {j:ℕ} {s ready f:MachineState}
    (obs:RoundObservation p A base j s ready f) (flag:f.indices 114016=2)
    (roots:Fin p.n→ℂ) (norms:∀ i,‖roots i‖≤2)
    (factor:(initialMatrix (physicalB p.n s) (physicalX p.n s) (physicalW p.n s) p.L p.delta p.radius).charpoly=
      ∏ i,(Polynomial.X-Polynomial.C (roots i))):
    ∀ i j,roots i≠physicalValues p.n s j ∧ ‖roots i-physicalValues p.n s j‖⁻¹≤H p :=by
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
  have margin:h+2*e+g*(n-1)+2*(n-1)≤(256*n*L)^8:=(paper_starter_exponents n L p.order p.level_positive).1
  have rootOld:=NLASeedOriginalCompleteMath.nodes_norm B X W poles obs.left_inverse obs.diagonalization obs.ledger.norm
  intro i j
  have apart:=old_pole_distance_lower B X W poles roots obs.right_inverse obs.left_inverse obs.diagonalization
    (fieldScale X) (fieldScale W) sigma (((2:ℝ)^g)⁻¹) (field_scale_positive n1 X).le (field_scale_positive n1 W).le
    ((by positivity : (0:ℝ)≤((2:ℝ)^h)⁻¹).trans low) (by positivity) (round_gap_scale obs) rootOld norms factor j i
  have dist:=pole_distance_dyadic sigma (fieldScale X) (fieldScale W) (((2:ℝ)^g)⁻¹) ‖roots i-poles j‖ n h e g low alpha beta le_rfl apart
  have pos:0<‖roots i-poles j‖:=lt_of_lt_of_le (by positivity) dist
  exact ⟨sub_ne_zero.mp (norm_pos_iff.mp pos),NLARootOldPoleEnvelopeAlgebra.reciprocal_distance_upper _ _ _ dist margin⟩
end NLARootBatch.ReferenceStarter
end
