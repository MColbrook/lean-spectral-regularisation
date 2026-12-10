module

public import SpectralRegularisation.Implementation.RootBatchNominalOverlapFactorWork

@[expose] public section

/-! The selected true rank-one cofactor product is the ordinary
transfer pairing times the spectral projector at the corresponding
matched root. Reuses the eigenvector argument of projector_pairing_identity. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAMatrixVectorNormBridge NLAPolynomialProjectorBounds
open scoped Matrix.Norms.L2Operator

theorem true_source_projector {n : ℕ} (D : SourceData n 1 1) (z : Fin n→ℂ)
    (i : Fin n) (near : ‖z i-D.μ i‖≤D.H⁻¹^(60*n)) :
    let x:=sourceRight D (D.μ i) 0
    let y:=sourceLeft D (D.μ i) 0
    let c:=sourcePairing D (D.μ i) 0 0
    let P:=polynomialProjector D.B D.μ i
    Matrix.vecMulVec (fun j=>x j 0) (fun j=>y 0 j)=c • P ∧
      0<‖x‖ ∧ 0<‖y‖ ∧ 0<‖c‖ ∧ ‖x‖*‖y‖=‖c‖*‖P‖ := by
  dsimp only
  let pick:=rankOnePick D z
  let x:=sourceRight D (D.μ i) (pick.rc i)
  let y:=sourceLeft D (D.μ i) (pick.lr i)
  let xv : EuclideanSpace ℂ (Fin n):=toLp 2 (fun j=>x j 0)
  let yv : EuclideanSpace ℂ (Fin n):=toLp 2 (fun j=>y 0 j)
  have h:=selected_true_eigenvectors D i (z i) near (pick.rr i) (pick.rc i) (pick.lr i) (pick.lc i)
    (pick.rightMax i) (pick.leftMax i)
  have nx : (fun j=>xv j)≠(0:Fin n→ℂ):=by
    intro eq
    apply h.1
    ext j k
    have hk : k=0:=Subsingleton.elim _ _
    subst k
    exact congrFun eq j
  have hx : D.B*x=D.μ i • x:=h.2.2.1
  have hy : y*D.B=D.μ i • y:=h.2.2.2
  have ex : D.B *ᵥ (fun j=>xv j)=D.μ i • (fun j=>xv j):=by
    ext j
    simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,xv] using congrArg (fun T : Matrix (Fin n) (Fin 1) ℂ=>T j 0) hx
  have ey : (fun j=>yv j) ᵥ* D.B=D.μ i • (fun j=>yv j):=by
    ext j
    simpa [Matrix.mul_apply,Matrix.vecMul,dotProduct,yv] using congrArg (fun T : Matrix (Fin 1) (Fin n) ℂ=>T 0 j) hy
  have phi:=NLASpectralProjectorPairing.outerProduct_eq_pairing_smul_projector D.B D.μ (current_roots_injective D)
    D.factor i (fun j=>xv j) (fun j=>yv j) nx ex ey
  have low:=selected_true_pairing_lower D i (z i) near (pick.rr i) (pick.rc i) (pick.lr i) (pick.lc i)
    (pick.rightMax i) (pick.leftMax i)
  have hc : 0<‖sourcePairing D (D.μ i) (pick.rc i) (pick.lr i)‖:=(pow_pos (inv_pos.mpr (by linarith [D.H_large] : 0<D.H)) (18*n)).trans_le low
  refine ⟨?_,norm_pos_iff.mpr h.1,norm_pos_iff.mpr h.2.1,hc,projector_pairing_identity D z pick i near⟩
  simpa only [sourcePairing,Matrix.mul_apply,dotProduct,xv,yv,x,y,pick,rankOnePick] using phi

end NLARootBatch.Gather
end
