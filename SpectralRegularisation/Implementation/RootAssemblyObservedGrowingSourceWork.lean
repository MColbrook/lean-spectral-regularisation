module

public import SpectralRegularisation.Implementation.RootAssemblyGrowingCoreEnvelopeWork
public import SpectralRegularisation.Implementation.RootAssemblyGrowingRadialInductionWork
public import SpectralRegularisation.Implementation.RootOldPoleInitialSourceWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation Matrix Polynomial NLARootOldPoleInitialBounds NLARootOldPoleReferenceDistance
  NLARootOldPoleInitialGeometry NLARootOldPoleInitialSource NLARootSeedTriangularSubstitutionBounds NLAResolventTrueVectors NLARootLocalStagePotential NLARootIndividualReference
open scoped BigOperators Matrix.Norms.L2Operator

/-- Genuine thin factors for a reached update, together with the retained radial
and discriminant lower bounds, furnish *all* of the paper's growing source data. -/
theorem observed_growing_source_data {p:Parameters} {A base:CMatrix p.n} {j r l steps:ℕ} {s ready selected:MachineState}
    (obs:RoundObservation p A base j s ready selected) (flag:selected.indices 114016=2) (B:CMatrix p.n)
    (Q:Matrix (Fin p.n) (Fin r) ℂ) (F:Matrix (Fin r) (Fin l) ℂ) (S:Matrix (Fin p.n) (Fin l) ℂ)
    (g:Fin r→ℝ) (h:Fin l→ℝ) (rle:r≤p.n) (lle:l≤p.n)
    (qNorm:‖Q‖≤1) (sNorm:‖S‖≤1) (qgram:Qᴴ*Q=diagonal (fun i=>(g i:ℂ))) (sgram:Sᴴ*S=diagonal (fun i=>(h i:ℂ)))
    (qLow:∀ i,(1/4:ℝ)≤g i) (sLow:∀ i,(1/4:ℝ)≤h i)
    (pert:physicalW p.n s*(B-physicalB p.n s)*physicalX p.n s=Q*F*Sᴴ)
    (norm:‖B‖≤2) (discr:G0 p≤‖B.charpoly.discr‖) (cap:steps≤T p)
    (floors:∀ i,((2:ℝ)^(starterEvaluationBits p+steps*(60*p.L)))⁻¹≤‖B.charpoly.eval (physicalValues p.n s i)‖):
    ∃ D:SourceData p.n r l,D.B=B ∧ D.Q=Q ∧ D.F=F ∧ D.S=S ∧ D.X₀=physicalX p.n s ∧ D.W₀=physicalW p.n s ∧
      D.eigenvals=physicalValues p.n s ∧ D.H=H p ∧ D.γR=g ∧ D.γL=h:=by
  let X:=physicalX p.n s
  let W:=physicalW p.n s
  let vals:=physicalValues p.n s
  have pn:=p.order
  have n1:1≤p.n:=by omega
  have wx:W*X=1:=obs.left_inverse
  have xw:X*W=1:=obs.right_inverse
  have diag:physicalB p.n s=X*diagonal vals*W:=obs.diagonalization
  have hb:B=X*(diagonal vals+Q*F*Sᴴ)*W:=by
    rw [←pert,Matrix.mul_add,Matrix.add_mul,←diag]
    change B=physicalB p.n s+X*(W*(B-physicalB p.n s)*X)*W
    have eq:X*(W*(B-physicalB p.n s)*X)*W=(X*W)*(B-physicalB p.n s)*(X*W):=by simp only [Matrix.mul_assoc]
    rw [eq,xw,Matrix.one_mul,Matrix.mul_one]
    abel
  have oldNorm:=NLASeedOriginalCompleteMath.nodes_norm _ X W vals wx diag obs.ledger.norm
  obtain ⟨roots,factor⟩:=exists_charpoly_root_factorization B
  have rootNorm(i:Fin p.n):‖roots i‖≤2:=by
    have root:B.charpoly.IsRoot (roots i):=by
      rw [Polynomial.IsRoot,factor,Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    exact (NLASpectralBounds.charpoly_root_norm_le_matrix_norm B _ root).trans norm
  have margin:starterEvaluationBits p+T p*(60*p.L)+2*(p.n-1)≤(256*p.n*p.L)^8:=
    (paper_radial_exponents p.n p.L p.order p.level_positive).1
  have room:starterEvaluationBits p+steps*(60*p.L)+2*(p.n-1)≤(256*p.n*p.L)^8:=by
    have:=Nat.mul_le_mul_right (60*p.L) cap
    omega
  have poles:=distances_from_evaluations B.charpoly vals roots factor oldNorm rootNorm floors room
  have gaps:=initial_root_gap_bounds p.delta pn p.level_positive p.delta_positive p.level_cover B roots factor norm discr
  have simple:=separable_of_discr_lower n1 B (G0 p) (G0_positive p) discr
  have env:=NLARootSeedInitialEnvelope.dyadic_envelope p.n p.L p.delta pn p.delta_positive (by linarith only [p.delta_half]) p.level_cover
  have el:sourceExponent p.n p.L≤(256*p.n*p.L)^8:=(paper_starter_exponents p.n p.L pn p.level_positive).2
  have exH:((2:ℝ)^sourceExponent p.n p.L)≤H p:=pow_le_pow_right₀ (by norm_num) el
  obtain ⟨xn,wn⟩:=observed_basis_norms obs flag
  have core:‖F‖≤4*‖physicalW p.n s*(B-physicalB p.n s)*physicalX p.n s‖:=
    (NLARootBatch.FactoredPerturbation.recovered_core Q S g h _ F qgram sgram qLow sLow pert).2
  let D:SourceData p.n r l:={
    B:=B, X₀:=X, W₀:=W, eigenvals:=vals, μ:=roots, Q:=Q, F:=F, S:=S, H:=H p, γR:=g, γL:=h
    dimension:=pn,inverse:=wx,matrix:=hb,factor:=factor,simple:=simple,matrixNorm:=norm,referenceNorm:=oldNorm
    H_large:=env.1,dimension_H:=env.2.1,rightRank:=rle,leftRank:=lle,Q_norm:=qNorm,S_norm:=sNorm
    F_norm:=growing_core_within_paper_H obs flag B norm F core,X_norm:=xn.trans exH,W_norm:=wn.trans exH
    gaps:=gaps,away:=fun i j=>(poles i j).1,referenceDistances:=fun i j=>(poles i j).2
    rightGram:=qgram,leftGram:=sgram,rightGramLower:=qLow,leftGramLower:=sLow }
  exact ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end NLARootBatch.ReferenceStarter
end
