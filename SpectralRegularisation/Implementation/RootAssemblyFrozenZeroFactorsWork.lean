module

public import SpectralRegularisation.Implementation.RootAssemblyFrozenInstalledPacketWork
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
open NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator BigOperators

/-- With no flagged original labels the corrected reference itself supplies
all seven clauses and the two sharp quantities passed up the recursion. -/
theorem frozen_zero_factors {p:Parameters} {A:CMatrix p.n} {scores:Fin p.n→ℝ} {flags:Finset (Fin p.n)} {s:MachineState}
    (I:FrozenInstalled p A scores flags s) (normA:‖A‖≤1) (acc:accelerated p) (zero:flags.card=0):
    let o:=referenceOutput p.n A s
    CorrectOutput A p.delta ((2:ℝ)^100) o ∧ ‖o.perturbation‖<p.delta/3 ∧
      projectorMass o≤8*Q p*Real.sqrt p.n ∧ inverseGap A o≤Q p:=by
  intro o
  let v:=physicalValues p.n s
  let X:=physicalX p.n s
  let W:=physicalW p.n s
  let B:=physicalB p.n s
  let σ:=NLASpectralBounds.nearestGap v
  let q:=Q p
  have bvB:matrix p.n s 120001=B:=NLARootInstalledArrayViews.matrix_words s _ _
  have bvX:matrix p.n s 120002=X:=NLARootInstalledArrayViews.matrix_words s _ _
  have bvW:matrix p.n s 120003=W:=NLARootInstalledArrayViews.matrix_words s _ _
  have bvNode:NLARootLiteralFirstSelection.nodes p.n s=v:=rfl
  have near:‖B-A‖<p.delta/3:=by simpa only [bvB] using I.close
  have xw:X*W=1:=by simpa only [bvX,bvW] using I.inverse.1
  have wx:W*X=1:=by simpa only [bvX,bvW] using I.inverse.2
  have diag:B=X*diagonal v*W:=by simpa only [bvB,bvX,bvW,bvNode] using I.diagonalization
  have inj:Function.Injective v:=by simpa only [bvNode] using I.injective
  have bounded:‖B‖≤2:=by
    have tri:=norm_add_le (B-A) A
    rw [sub_add_cancel] at tri
    linarith only [tri,near,normA,p.delta_half]
  have hr:=p.radius_positive
  have hq:0≤q:=by dsimp [q,Q,M];positivity
  have nodes (i:Fin p.n):‖v i‖≤2:=by
    have rr:=(isRoot_of_diagonalization_iff B X W v wx diag _).mpr ⟨i,rfl⟩
    exact (NLASpectralBounds.charpoly_root_norm_le_matrix_norm B _ rr).trans bounded
  have sigma (i:Fin p.n):=NLASpectralBounds.nearestGap_positive_attained_minimum v inj i
    (NLASpectralBounds.fin_has_other_index p.order i)
  have cap (i:Fin p.n):‖basisProjector X W i‖≤q*σ i:=by
    have empty:i∉flags:=by rw [Finset.card_eq_zero.mp zero];simp
    simpa only [bvX,bvW,bvNode] using I.cap i empty
  have small (i:Fin p.n):σ i≤4:=by
    obtain ⟨k,_,hit⟩:=(sigma i).2.1
    change NLASpectralBounds.nearestGap v i≤4
    rw [hit];exact (norm_sub_le _ _).trans (by linarith only [nodes i,nodes k])
  have pair (i j:Fin p.n) (ne:i≠j):σ i≤dist (v i) (v j):=by
    rw [dist_eq_norm];exact (sigma i).2.2 j ne.symm
  obtain ⟨mass,_,sep⟩:=terminal_bounds X W v q σ hq wx nodes (fun i=>(sigma i).1.le) small pair cap
  obtain ⟨pos,⟨i,j,ne,eq⟩,_⟩:=spectralGap_is_positive_minimum p.order B X W v wx diag inj
  have inverse:1/spectralGap B≤q:=by rw [eq];exact sep i j ne
  have ratio:eigenbasisConditionNumber B/spectralGap B≤(2:ℝ)^100*((p.n:ℝ)/p.delta)^(20/3:ℝ):=by
    have cond:=NLARootAssemblyProjectorSum.conditionNumber_le_sum_projector_norms B X W v xw wx diag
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
    refine ⟨near.trans (by have:=p.delta_positive;linarith),inj,xw,wx,?_,?_,?_⟩
    all_goals change _;rw [show A+(B-A)=B by abel]
    · exact diag
    · exact pos
    · exact ratio
  change CorrectOutput A p.delta ((2:ℝ)^100) ⟨B-A,v,X,W⟩ ∧ ‖B-A‖<p.delta/3 ∧
      projectorMass ⟨B-A,v,X,W⟩≤8*Q p*Real.sqrt p.n ∧ inverseGap A ⟨B-A,v,X,W⟩≤Q p
  refine ⟨main,near,mass,?_⟩
  change 1/spectralGap (A+(B-A))≤q
  rw [show A+(B-A)=B by abel];exact inverse
end NLARootIndividualReference
end
