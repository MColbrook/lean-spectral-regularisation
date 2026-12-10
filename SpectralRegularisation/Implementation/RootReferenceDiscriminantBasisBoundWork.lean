module

public import SpectralRegularisation.Implementation.RootTerminalFixedEnergyWindowWork
public import SpectralRegularisation.Implementation.RootOldPoleReferenceDistanceWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootOldPoleDyadicScale NLARootOldPoleRootGap NLAMatrixVectorNormBridge
  NLAPolynomialProjectorBounds NLASpectralProjectorPairing
open scoped BigOperators Matrix.Norms.L2Operator

def referenceGapBits (p : Parameters) := p.L*(p.n*(p.n-1))+4+2*(p.n*(p.n-1))

theorem discriminant_gap_window (p : Parameters) (B : CMatrix p.n) (v : Fin p.n→ℂ)
    (fac : B.charpoly=∏ j,(Polynomial.X-Polynomial.C (v j)))
    (normB : ‖B‖≤2) (floor : G0 p≤‖B.charpoly.discr‖) :
    (∀ i,‖v i‖≤2) ∧ ∀ i j,i≠j → ((2:ℝ)^(referenceGapBits p))⁻¹≤‖v i-v j‖ := by
  have inside (i : Fin p.n) : ‖v i‖≤2:=by
    apply (NLASpectralBounds.charpoly_root_norm_le_matrix_norm B _ _).trans normB
    rw [Polynomial.IsRoot,fac,Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have init:=gap_G0_dyadic p.delta p.delta_positive p.level_cover (by have:=p.order;omega : 1≤p.n)
  have den : (4:ℝ)^(p.n*(p.n-1))≤(2:ℝ)^(2*(p.n*(p.n-1))):=by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,←pow_mul]
  have low:=div_lower_dyadic (G0 p) ((4:ℝ)^(p.n*(p.n-1))) _ _ init (by positivity) den
  exact ⟨inside,fun i j diff=>low.trans (charpoly_root_gap_lower p.order B v fac inside _ floor i j diff)⟩

theorem normalized_inverse_row (p : Parameters) (B X W : CMatrix p.n) (v : Fin p.n→ℂ)
    (inv : W*X=1) (diag : B=X*diagonal v*W) (inj : Function.Injective v)
    (normB : ‖B‖≤2) (floor : G0 p≤‖B.charpoly.discr‖)
    (i : Fin p.n) (col : (8/9:ℝ)≤‖columnMatrix X i‖) :
    ‖rowMatrix W i‖≤2*((2:ℝ)^(referenceGapBits p))^(2*p.n) := by
  let S:=(2:ℝ)^(referenceGapBits p)
  let x : EuclideanSpace ℂ (Fin p.n):=WithLp.toLp 2 (fun j=>X j i)
  let y : EuclideanSpace ℂ (Fin p.n):=WithLp.toLp 2 (W i)
  have fac:=charpoly_of_diagonalization B X W v inv diag
  obtain ⟨inside,distance⟩:=discriminant_gap_window p B v fac normB floor
  rw [column_operator_norm_eq_euclidean] at col
  change (8/9:ℝ)≤‖x‖ at col
  have nz : x≠0:=by intro he;rw [he,norm_zero] at col;norm_num at col
  have bx : B*X=X*diagonal v:=by rw [diag,Matrix.mul_assoc,inv,Matrix.mul_one]
  have wb : W*B=diagonal v*W:=by rw [diag,←Matrix.mul_assoc,←Matrix.mul_assoc,inv,Matrix.one_mul]
  have right : B *ᵥ (fun j=>x j)=v i • (fun j=>x j):=by
    ext j
    have e:=congrFun (congrFun bx j) i
    rw [Matrix.mul_diagonal] at e
    simpa only [x,Matrix.mulVec,Matrix.mul_apply,dotProduct,Pi.smul_apply,smul_eq_mul,mul_comm (v i)] using e
  have left : (fun j=>y j) ᵥ* B=v i • (fun j=>y j):=by
    ext j
    have e:=congrFun (congrFun wb i) j
    rw [Matrix.diagonal_mul] at e
    simpa only [y,Matrix.vecMul,Matrix.mul_apply,dotProduct,Pi.smul_apply,smul_eq_mul] using e
  have dot : (fun j=>y j) ⬝ᵥ (fun j=>x j)=1:=by
    have e:=congrFun (congrFun inv i) i
    simpa only [x,y,Matrix.mul_apply,Matrix.one_apply_eq,dotProduct] using e
  have sz : (4:ℝ)≤S:=by
    have ex : 2≤referenceGapBits p:=by unfold referenceGapBits;omega
    exact (by norm_num : (4:ℝ)=(2:ℝ)^2).le.trans (pow_le_pow_right₀ (by norm_num) ex)
  have h:=pairing_lower_bound B v inj fac i x y nz right left S sz normB inside (fun j d=>distance i j d.symm)
  rw [dot,norm_one] at h
  have hp : 0<S^(2*p.n):=pow_pos (by linarith only [sz]) _
  have bound : ‖x‖*‖y‖≤S^(2*p.n):=by
    have hh : (‖x‖*‖y‖)/S^(2*p.n)≤1:=by simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using h
    simpa only [one_mul] using (div_le_iff₀ hp).mp hh
  rw [row_operator_norm_eq_euclidean]
  change ‖y‖≤2*S^(2*p.n)
  nlinarith only [bound,mul_le_mul_of_nonneg_right col (norm_nonneg y),hp.le]

theorem normalized_inverse_norm (p : Parameters) (B X W : CMatrix p.n) (v : Fin p.n→ℂ)
    (inv : W*X=1) (diag : B=X*diagonal v*W) (inj : Function.Injective v)
    (normB : ‖B‖≤2) (floor : G0 p≤‖B.charpoly.discr‖)
    (cols : ∀ i,(8/9:ℝ)≤‖columnMatrix X i‖) :
    ‖W‖≤(p.n:ℝ)*(2*((2:ℝ)^(referenceGapBits p))^(2*p.n)) := by
  apply (operator_le_frob W).trans
  exact NLASourceDiagonalisationAccuracy.frobenius_le_dimension_mul_rows (by have:=p.order;omega) W _ (by positivity)
    (fun i=>normalized_inverse_row p B X W v inv diag inj normB floor i (cols i))
end NLARootTerminalContinuation
end
