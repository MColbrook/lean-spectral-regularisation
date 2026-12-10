module

public import SpectralRegularisation.Implementation.RootAssemblyObservedStarterGeometryWork
public import SpectralRegularisation.Implementation.RootAssemblyObservedStarterPoleDistancesWork
public import SpectralRegularisation.Implementation.RootOldPoleInitialSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation Matrix Polynomial WithLp
  NLARootOldPoleDirections NLARootOldPoleFrobenius NLARootOldPoleDiscriminant
  NLARootOldPoleInitialBounds NLARootOldPoleReferenceDistance
  NLARootOldPoleInitialGeometry NLARootOldPoleFlatAlgebra NLARootOldPoleOneColumn
  NLARootSeedTriangularSubstitutionBounds NLAResolventTrueVectors NLARootOldPoleInitialSource
  NLARootLocalStagePotential NLARootIndividualReference
open scoped BigOperators Matrix.Norms.L2Operator

/-- Paper source data of the old-pole-avoiding perturbation, at a reached low-weight
batch exit. Its simple roots are supplied by characteristic factorization. -/
theorem observed_starter_source_data {p:Parameters} {A base:CMatrix p.n} {j:ℕ} {s ready f:MachineState}
    (obs:RoundObservation p A base j s ready f) (flag:f.indices 114016=2)
    (q:Fin p.n→ℂ) (c gamma:ℝ) (hc:0<c) (hq:∀ i,q i=(1:ℂ)/(c:ℂ))
    (hQ:‖(toLp 2 q : EuclideanSpace ℂ (Fin p.n))‖≤1)
    (hGamma:gamma=(p.n:ℝ)/c^2) (hGammaLower:(1/4:ℝ)≤gamma)
    (hGram:(column q)ᴴ*column q=diagonal (fun _ : Fin 1=>(gamma:ℂ))) :
    let B:=physicalB p.n s
    let X:=physicalX p.n s
    let Y:=physicalW p.n s
    let values:=physicalValues p.n s
    ∃ D:SourceData p.n 1 1, D.B=initialMatrix B X Y p.L p.delta p.radius ∧
      D.X₀=X ∧ D.W₀=Y ∧ D.eigenvals=values ∧ D.Q=column q ∧ D.S=column q ∧
      D.F=core (initialCore X Y p.L p.delta p.radius c) ∧ D.H=H p ∧
      D.γR=(fun _=>gamma) ∧ D.γL=(fun _=>gamma) ∧
      frob (D.B-B)≤eta p ∧ (1-1/(500*(p.n:ℝ)^3))*‖B.charpoly.discr‖≤‖D.B.charpoly.discr‖ ∧
      8*G0 p≤‖D.B.charpoly.discr‖:=by
  intro B X Y values
  let n:=p.n
  let L:=p.L
  let delta:=p.delta
  let radius:=p.radius
  let Bnew:=initialMatrix B X Y L delta radius
  let K:=initialCore X Y L delta radius c
  have hn:2≤n:=p.order
  have hn1:1≤n:=by omega
  have hL:1≤L:=p.level_positive
  have hd:0<delta:=p.delta_positive
  have hu:delta<1/2:=p.delta_half
  have hu1:delta≤1:=by linarith
  have hr:0<radius:=p.radius_positive
  have hCover:64*(n:ℝ)/delta≤(2:ℝ)^L:=p.level_cover
  have hYX:Y*X=1:=obs.left_inverse
  have hB:B=X*diagonal values*Y:=obs.diagonalization
  have hOld:=NLASeedOriginalCompleteMath.nodes_norm B X Y values hYX hB obs.ledger.norm
  obtain ⟨hMove,hNorm,hKeep,hLower8,hSimple⟩:=observed_starter_geometry obs
  have hG:G0 p>0:=G0_positive p
  have hLower:paperG0 n delta≤‖Bnew.charpoly.discr‖:=by change G0 p≤_;linarith only [hG,hLower8]
  obtain ⟨xnorm,ynorm⟩:=observed_basis_norms obs flag
  have budget:= (paper_starter_exponents n L hn hL).2
  have enlarge:(2:ℝ)^sourceExponent n L≤(2:ℝ)^((256*n*L)^8):=pow_le_pow_right₀ (by norm_num) budget
  have hXH:=xnorm.trans enlarge
  have hYH:=ynorm.trans enlarge
  obtain ⟨roots,hFactor⟩:=exists_charpoly_root_factorization Bnew
  have hRootNorm (i:Fin n):‖roots i‖≤2:=by
    have hr0:Bnew.charpoly.IsRoot (roots i):=by
      rw [Polynomial.IsRoot,hFactor,Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    exact (NLASpectralBounds.charpoly_root_norm_le_matrix_norm Bnew _ hr0).trans hNorm
  have hPole:=observed_starter_pole_distances obs flag roots hRootNorm hFactor
  have hGaps:=initial_root_gap_bounds delta hn hL hd hCover Bnew roots hFactor hNorm hLower
  obtain ⟨hSigma,hSigmaBudget,_⟩:=update_scale_geometry delta radius hn1 hL hd hu hr
  have hSigmaOne : updateScale n L delta radius ≤ 1 := by linarith only [hSigmaBudget,hu]
  have hC2 : c^2 ≤ 4*(n:ℝ) := scale_squared_le n c hc (by rw [←hGamma];exact hGammaLower)
  have hK : 0 < K := core_positive _ _ _ _ hSigma (field_scale_positive hn1 X) (field_scale_positive hn1 Y) hc
  have hKFour : K ≤ 4 := core_le_four n _ _ _ _
    (field_scale_positive hn1 X).le (field_scale_positive hn1 Y).le hSigma.le hSigmaOne
    (field_scale_le_one hn1 Y) (field_scale_n_le_one hn1 X) hC2
  have hColumn : ‖column q‖ ≤ 1 := by rw [column_norm];exact hQ
  have hEnvelope:=NLARootSeedInitialEnvelope.dyadic_envelope n L delta hn hd hu1 hCover
  have hF : ‖core K‖ ≤ (2:ℝ)^((256*n*L)^8) := by
    rw [core_norm,abs_of_nonneg hK.le]
    exact hKFour.trans ((by norm_num : (4:ℝ) ≤ 100).trans hEnvelope.1)
  have hMatrix : Bnew=X*(diagonal values+column q*core K*(column q)ᴴ)*Y :=
    (flat_coordinate_update B X Y values q hB c (fieldScale X) (fieldScale Y)
      (updateScale n L delta radius) (ne_of_gt hc) hq).symm
  let D : SourceData n 1 1 := {
    B:=Bnew
    X₀:=X
    W₀:=Y
    eigenvals:=values
    μ:=roots
    Q:=column q
    F:=core K
    S:=column q
    H:=(2:ℝ)^((256*n*L)^8)
    γR:=fun _=>gamma
    γL:=fun _=>gamma
    dimension:=hn
    inverse:=hYX
    matrix:=hMatrix
    factor:=hFactor
    simple:=hSimple
    matrixNorm:=hNorm
    referenceNorm:=hOld
    H_large:=hEnvelope.1
    dimension_H:=hEnvelope.2.1
    rightRank:=hn1
    leftRank:=hn1
    Q_norm:=hColumn
    S_norm:=hColumn
    F_norm:=hF
    X_norm:=hXH
    W_norm:=hYH
    gaps:=hGaps
    away:=fun i j=>(hPole i j).1
    referenceDistances:=fun i j=>(hPole i j).2
    rightGram:=hGram
    leftGram:=hGram
    rightGramLower:=fun _=>hGammaLower
    leftGramLower:=fun _=>hGammaLower }
  exact ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hMove,hKeep,hLower8⟩

end NLARootBatch.ReferenceStarter
end
