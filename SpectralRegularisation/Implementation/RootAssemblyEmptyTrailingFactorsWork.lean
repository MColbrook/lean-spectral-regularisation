module

public import SpectralRegularisation.Implementation.RootAssemblyActualStageGrowthWork
public import SpectralRegularisation.Implementation.RootAssemblyFinalWork
public import SpectralRegularisation.Implementation.RootAssemblyTerminalOutputFactorsWork
public import SpectralRegularisation.Implementation.RootAssemblyFirstReturnWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootLiteralFirstSelection NLARootAssemblyFirstStop NLARootAssemblyGridOrigin NLARootAssemblyChildReceiver
  NLARootAssemblyPrivateReturn NLARootAssemblyFinal NLARootTerminalContinuation NLARootInstalledReturnAnalysis
  NLAIndividualReferenceSelector NLARootAssemblyProjectorSum
open scoped Matrix.Norms.L2Operator BigOperators

/-- When the positive retained stop has no trailing eigenvalues, this same
physical reference supplies its sharp recursive projector and gap estimates. -/
theorem zero_trailing_factors {p:Parameters} {A base:CMatrix p.n} {j:ℕ} {b r s:MachineState}
    (h:RoundObservation p A base j b r s) (acc:accelerated p) (zero:s.indices 114013=0):
    let o:=referenceOutput p.n A s
    CorrectOutput A p.delta ((2:ℝ)^100) o ∧ ‖o.perturbation‖<p.delta/3 ∧
      projectorMass o≤8*Q p*Real.sqrt p.n ∧ inverseGap A o≤Q p:=by
  intro o
  have gate:¬p.n<1048576:=not_lt.mpr acc.2
  have threshold:=h.threshold
  rw [if_neg gate] at threshold
  have zr:badCount r=0:=h.result.cache.stable.bad.symm.trans zero
  let v:=physicalValues p.n b
  let X:=physicalX p.n b
  let W:=physicalW p.n b
  let B:=physicalB p.n b
  let σ:=NLASpectralBounds.nearestGap v
  let q:=Q p
  have hr:=p.radius_positive
  have hq:0≤q:=by dsimp [q,Q,M];positivity
  obtain ⟨_,near,bound,_,_⟩:=terminal_ledger_window h.seed h.ledger
  have nodes (i:Fin p.n):‖v i‖≤2:=by
    have rr:=(isRoot_of_diagonalization_iff B X W v h.left_inverse h.diagonalization _).mpr ⟨i,rfl⟩
    exact (NLASpectralBounds.charpoly_root_norm_le_matrix_norm B _ rr).trans bound.le
  have sigma (i:Fin p.n):=NLASpectralBounds.nearestGap_positive_attained_minimum v h.injective i
    (NLASpectralBounds.fin_has_other_index p.order i)
  have cap (i:Fin p.n):‖basisProjector X W i‖≤q*σ i:=by
    have pass:=bad_zero_all r zr i (by rw [h.scan_dimension];exact i.isLt)
    rw [h.scores i,threshold] at pass
    exact (div_le_iff₀ (sigma i).1).mp ((sq_le_sq₀ (div_nonneg (norm_nonneg _) (sigma i).1.le) hq).mp pass)
  have small (i:Fin p.n):σ i≤4:=by
    obtain ⟨k,_,hit⟩:=(sigma i).2.1
    change NLASpectralBounds.nearestGap v i≤4
    rw [hit];exact (norm_sub_le _ _).trans (by linarith only [nodes i,nodes k])
  have pair (i j:Fin p.n) (ne:i≠j):σ i≤dist (v i) (v j):=by
    rw [dist_eq_norm];exact (sigma i).2.2 j ne.symm
  obtain ⟨mass,_,sep⟩:=terminal_bounds X W v q σ hq h.left_inverse nodes (fun i=>(sigma i).1.le) small pair cap
  obtain ⟨pos,⟨i,j,ne,eq⟩,_⟩:=spectralGap_is_positive_minimum p.order B X W v h.left_inverse h.diagonalization h.injective
  have inverse:1/spectralGap B≤q:=by rw [eq];exact sep i j ne
  have ratio:eigenbasisConditionNumber B/spectralGap B≤(2:ℝ)^100*((p.n:ℝ)/p.delta)^(20/3:ℝ):=by
    have cond:=NLARootAssemblyProjectorSum.conditionNumber_le_sum_projector_norms B X W v h.right_inverse h.left_inverse h.diagonalization
    have whole:4≤(p.n:ℝ):=by exact_mod_cast (show 4≤p.n by have :=acc.2;omega)
    have hs:Real.sqrt p.n≤(p.n:ℝ)/2:=by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      nlinarith [mul_nonneg (Nat.cast_nonneg p.n) (sub_nonneg.mpr whole)]
    have budget:=NLARootAssemblyFirstReturn.all_retained_budget p q hq
      (by dsimp [q,Q,M];apply le_of_eq;ring)
    calc
      _ = eigenbasisConditionNumber B*(1/spectralGap B):=by ring
      _ ≤ (8*q*Real.sqrt p.n)*q:=mul_le_mul (cond.trans mass) inverse (by positivity) (by positivity)
      _ ≤ (8*q*((p.n:ℝ)/2))*q:=by gcongr
      _ = 4*(p.n:ℝ)*q^2:=by ring
      _ ≤ _:=budget
  have main:CorrectOutput A p.delta ((2:ℝ)^100) ⟨B-A,v,X,W⟩:=by
    refine ⟨near.trans (by have:=p.delta_positive;linarith),h.injective,h.right_inverse,h.left_inverse,?_,?_,?_⟩
    all_goals change _;rw [show A+(B-A)=B by abel]
    · exact h.diagonalization
    · exact pos
    · exact ratio
  obtain ⟨bb,_,xx,ww,vv⟩:=read_after_selector h.frame h.live
  have same:o=⟨B-A,v,X,W⟩:=by simp only [o,referenceOutput,bb,xx,ww,vv,B,X,W,v]
  rw [same]
  refine ⟨main,near,mass,?_⟩
  change 1/spectralGap (A+(B-A))≤q
  rw [show A+(B-A)=B by abel];exact inverse
end NLARootIndividualReference
end
