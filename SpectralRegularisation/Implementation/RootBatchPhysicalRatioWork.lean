module

public import SpectralRegularisation.Implementation.RootBatchScoreWindowWork
public import SpectralRegularisation.Implementation.RootGeneralCandidateSelectedWork

@[expose] public section

/-! The marked-label score from the actual selected resolvent vectors, their
ordinary row-column pairing, and the nearest matched root. The true
quantity is the norm of the polynomial spectral projector divided by its
true nearest gap. All cofactor choices are covered. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open Matrix WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAMatrixVectorNormBridge NLAPolynomialProjectorBounds
open scoped Matrix.Norms.L2Operator

def candidateRatio {n r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ) (pick : Selected D z) (i : Fin n) : ℝ :=
  ‖sourceRight D (z i) (pick.rc i)‖*‖sourceLeft D (z i) (pick.lr i)‖/
    (‖sourcePairing D (z i) (pick.rc i) (pick.lr i)‖*nearestGap z i)

def trueRatio {n r s : ℕ} (D : SourceData n r s) (i : Fin n) : ℝ :=
  ‖polynomialProjector D.B D.μ i‖/nearestGap D.μ i

theorem projector_pairing_identity {n r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ) (pick : Selected D z)
    (i : Fin n) (near : ‖z i-D.μ i‖≤D.H⁻¹^(60*n)) :
    ‖sourceRight D (D.μ i) (pick.rc i)‖*‖sourceLeft D (D.μ i) (pick.lr i)‖ =
      ‖sourcePairing D (D.μ i) (pick.rc i) (pick.lr i)‖*‖polynomialProjector D.B D.μ i‖ := by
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
  have prod : ‖xv‖*‖yv‖=‖(fun j=>yv j) ⬝ᵥ (fun j=>xv j)‖*‖polynomialProjector D.B D.μ i‖:=by
    rw [←NLAEuclideanOuterProduct.outerProduct_norm xv yv,phi,norm_smul]
  have XN : ‖xv‖=‖x‖:=(column_operator_norm_eq_euclidean x).symm
  have YN : ‖yv‖=‖y‖:=(row_operator_norm_eq_euclidean y).symm
  rw [XN,YN] at prod
  simpa only [sourcePairing,Matrix.mul_apply,dotProduct,xv,yv,x,y] using prod

theorem small_error_quarter {n : ℕ} (hn : 2≤n) {a b : ℝ} (bp : 0≤b)
    (err : |a-b| < (1/(100*(n:ℝ)^2))*b) : withinQuarter a b := by
  have nn : (1:ℝ)≤n:=by exact_mod_cast (show 1≤n by omega)
  have den : (0:ℝ)<100*(n:ℝ)^2:=by positivity
  have scale : 1/(100*(n:ℝ)^2) ≤ 1/4 := (div_le_iff₀ den).mpr (by nlinarith [sq_nonneg ((n:ℝ)-1)])
  have e:=lt_of_lt_of_le err (mul_le_mul_of_nonneg_right scale bp)
  obtain ⟨l,u⟩:=abs_lt.mp e
  constructor <;> linarith

theorem candidate_ratio_accuracy {n r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ)
    (pick : Selected D z) (near : ∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*n)) (inj : Function.Injective z) (i : Fin n) :
    trueRatio D i/4≤candidateRatio D z pick i ∧ candidateRatio D z pick i≤4*trueRatio D i := by
  have near' := source_resolvent_vector_accuracy D i (z i) (near i) (pick.rr i) (pick.rc i) (pick.lr i) (pick.lc i)
    (pick.rightMax i) (pick.leftMax i)
  obtain ⟨_,_,rx,ly,_,pc⟩:=near'
  have eigen:=selected_true_eigenvectors D i (z i) (near i) (pick.rr i) (pick.rc i) (pick.lr i) (pick.lc i)
    (pick.rightMax i) (pick.leftMax i)
  have lower:=selected_true_pairing_lower D i (z i) (near i) (pick.rr i) (pick.rc i) (pick.lr i) (pick.lc i)
    (pick.rightMax i) (pick.leftMax i)
  have pairP : 0<‖sourcePairing D (D.μ i) (pick.rc i) (pick.lr i)‖:=
    (pow_pos (inv_pos.mpr (by linarith [D.H_large] : 0<D.H)) (18*n)).trans_le lower
  have gp:=(nearestGap_positive_attained_minimum D.μ (current_roots_injective D) i (fin_has_other_index D.dimension i)).1
  have xp : 0<‖sourceRight D (D.μ i) (pick.rc i)‖:=norm_pos_iff.mpr eigen.1
  have yp : 0<‖sourceLeft D (D.μ i) (pick.lr i)‖:=norm_pos_iff.mpr eigen.2.1
  have both:=ratio_four xp yp pairP gp
    (small_error_quarter D.dimension (norm_nonneg _) rx) (small_error_quarter D.dimension (norm_nonneg _) ly)
    (small_error_quarter D.dimension (norm_nonneg _) pc) (nearest_quarter D z near inj i)
  rw [projector_pairing_identity D z pick i (near i),mul_div_mul_left _ _ pairP.ne'] at both
  exact both

end NLARootBatch
end
