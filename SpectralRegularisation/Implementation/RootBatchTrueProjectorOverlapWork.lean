module

public import SpectralRegularisation.Implementation.RootBatchNominalOverlapFactorWork

@[expose] public section

/-! The transfer-pairing denominator cancels against the norm of the
true simple spectral projector. This turns the two unit-vector tests
into a relative projector-overlap bound. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate
  NLAResolventVectorAccuracy NLASpectralBounds NLAMatrixVectorNormBridge NLAPolynomialProjectorBounds
open scoped Matrix.Norms.L2Operator

theorem transfer_overlap {n : ℕ} (x : Matrix (Fin n) (Fin 1) ℂ) (y : Matrix (Fin 1) (Fin n) ℂ)
    (u v : EuclideanSpace ℂ (Fin n)) (vr : ∀ i,star (v i)=v i) (P : CMatrix n) (c : ℂ)
    (xn : 0<‖x‖) (yn : 0<‖y‖) (cn : 0<‖c‖)
    (fac : Matrix.vecMulVec (fun i=>x i 0) (fun j=>y 0 j)=c • P)
    (sizes : ‖x‖*‖y‖=‖c‖*‖P‖) :
    ‖projectorOverlap P (fun j=>u j) (fun j=>v j)‖=‖P‖*
      ‖inner ℂ (((‖colVec x‖⁻¹:ℝ):ℂ) • colVec x) v‖ * ‖inner ℂ (((‖rowVec y‖⁻¹:ℝ):ℂ) • rowVec y) u‖ := by
  have eq:=nominal_factor x y u v vr
  rw [fac,overlap_smul] at eq
  have eqn:=congrArg norm eq
  rw [norm_mul,norm_mul] at eqn
  rw [normed_inner,normed_inner,col_norm,row_norm]
  apply (mul_left_cancel₀ cn.ne')
  calc
    _ = _ := eqn
    _ = (‖x‖*‖y‖)*((‖x‖⁻¹)*‖inner ℂ (colVec x) v‖)*((‖y‖⁻¹)*‖inner ℂ (rowVec y) u‖) := by
      field_simp [xn.ne',yn.ne']
    _ = _ := by rw [sizes];ring

theorem nominal_mark {n k : ℕ} (w : scalingWitness true n k) (hn : 1≤n) (proj a b : ℝ)
    (pn : 0≤proj) (la : 1/(16*2^k)≤a) (lb : 1/(16*2^k)≤b) :
    proj/((2:ℝ)^10*n)≤proj*a*b := by
  have sq:=dyadic_square hn w
  have nn : (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have pos : (0:ℝ)<2^k:=by positivity
  have denom : 0<(16:ℝ)*2^k:=by positivity
  have ab := mul_le_mul la lb (by positivity) ((by positivity : 0≤1/((16:ℝ)*2^k)).trans la)
  have powers : (1/((16:ℝ)*2^k))*(1/(16*2^k))=1/(256*(2^k:ℝ)^2):=by ring
  rw [powers] at ab
  have compare : 1/((2:ℝ)^10*n)≤1/(256*(2^k:ℝ)^2):=by
    apply one_div_le_one_div_of_le (by positivity)
    norm_num
    linarith only [sq]
  have result:=mul_le_mul_of_nonneg_left (compare.trans ab) pn
  simpa only [one_div,div_eq_mul_inv,mul_assoc,one_mul] using result

end NLARootBatch.Gather
end
