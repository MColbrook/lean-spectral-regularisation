module

public import SpectralRegularisation.Implementation.RootBatchTrueSourceProjectorWork
public import SpectralRegularisation.Implementation.RootBatchGatherTrueMassWork

@[expose] public section

/-! Extension of the checked rank-one batch cofactor and sign-transfer
proofs to the actual right and left cofactor maximizers at arbitrary
reference-factor widths. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAMatrixVectorNormBridge NLAPolynomialProjectorBounds
open scoped Matrix.Norms.L2Operator

theorem selected_mass_at_true_nodes {n m k r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ) (pick : Selected D z) (ids : Fin m→Fin n)
    (near : ∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*n)) (mem : ℕ→ℝ)
    (signs : ComputedSignDirections true (fun _ : Fin m=>(1:ℝ))
      (fun j i=>sourceLeft D (z (ids i)) (pick.lr (ids i)) 0 j) (fun j i=>sourceRight D (z (ids i)) (pick.rc (ids i)) j 0) mem k) :
    let l:=fun i=>rowVec (sourceLeft D (D.μ (ids i)) (pick.lr (ids i)))
    let r:=fun i=>colVec (sourceRight D (D.μ (ids i)) (pick.rc (ids i)))
    (m:ℝ)/25≤∑ i : Fin m,if
      1/(16*(2^k:ℝ))≤‖inner ℂ (scaledFamily l l i) (storedOutputDirection n mem (scaledOutputBase m n))‖ ∧
      1/(16*(2^k:ℝ))≤‖inner ℂ (scaledFamily r r i) (storedOutputDirection n mem (scaledOutputBase m n+n))‖
      then (1:ℝ) else 0 := by
  intro l r
  let l' : Fin m→EuclideanSpace ℂ (Fin n):=fun i=>rowVec (sourceLeft D (z (ids i)) (pick.lr (ids i)))
  let r' : Fin m→EuclideanSpace ℂ (Fin n):=fun i=>colVec (sourceRight D (z (ids i)) (pick.rc (ids i)))
  have data (i : Fin m):=source_resolvent_vector_accuracy D (ids i) (z (ids i)) (near _) (pick.rr (ids i)) (pick.rc (ids i)) (pick.lr (ids i)) (pick.lc (ids i))
    (pick.rightMax (ids i)) (pick.leftMax (ids i))
  have ev (i : Fin m):=selected_true_eigenvectors D (ids i) (z (ids i)) (near _) (pick.rr (ids i)) (pick.rc (ids i)) (pick.lr (ids i)) (pick.lc (ids i))
    (pick.rightMax (ids i)) (pick.leftMax (ids i))
  apply paired_actual_mass (by have:=D.dimension;omega) l' r' l r mem
  · simpa only [l',r',rowVec,colVec,PiLp.toLp_apply,star_star] using signs
  · intro i
    apply norm_pos_iff.mp
    exact (row_norm _).symm ▸ norm_pos_iff.mpr (ev i).2.1
  · intro i
    apply norm_pos_iff.mp
    exact (col_norm _).symm ▸ norm_pos_iff.mpr (ev i).1
  · intro i
    dsimp only [l',l];rw [row_sub,row_norm,row_norm];exact (data i).2.1.le
  · intro i
    dsimp only [r',r];rw [col_sub,col_norm,col_norm];exact (data i).1.le


theorem selected_source_projector {n r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ) (pick : Selected D z)
    (i : Fin n) (near : ‖z i-D.μ i‖≤D.H⁻¹^(60*n)) :
    let x:=sourceRight D (D.μ i) (pick.rc i)
    let y:=sourceLeft D (D.μ i) (pick.lr i)
    let c:=sourcePairing D (D.μ i) (pick.rc i) (pick.lr i)
    let P:=polynomialProjector D.B D.μ i
    Matrix.vecMulVec (fun j=>x j 0) (fun j=>y 0 j)=c • P ∧
      0<‖x‖ ∧ 0<‖y‖ ∧ 0<‖c‖ ∧ ‖x‖*‖y‖=‖c‖*‖P‖ := by
  dsimp only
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
  simpa only [sourcePairing,Matrix.mul_apply,dotProduct,xv,yv,x,y] using phi


end NLARootBatch.Gather
end
