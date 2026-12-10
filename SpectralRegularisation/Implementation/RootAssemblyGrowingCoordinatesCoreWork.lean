module

public import SpectralRegularisation

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.FactoredPerturbation
open Matrix NLAResolventVectorNormLower
open scoped Matrix.Norms.L2Operator

def coordinates {n r:ℕ} (Q:Matrix (Fin n) (Fin r) ℂ) (g:Fin r→ℝ):=
  diagonal (fun i=>(g i:ℂ)⁻¹)*Qᴴ

/-- For columns of length at least one half, their coordinate map has
operator norm at most two. This uses the exact diagonal Gram identity. -/
theorem coordinates_norm {n r:ℕ} (Q:Matrix (Fin n) (Fin r) ℂ) (g:Fin r→ℝ)
    (gram:Qᴴ*Q=diagonal (fun i=>(g i:ℂ))) (lower:∀ i,(1/4:ℝ)≤g i):‖coordinates Q g‖≤2:=by
  let d:=diagonal (fun i=>(g i:ℂ)⁻¹)
  have self:dᴴ=d:=by
    ext i j
    by_cases same:i=j
    · subst j;simp [d,Matrix.conjTranspose_apply]
    · simp [d,Matrix.conjTranspose_apply,Matrix.diagonal_apply_ne _ same,Matrix.diagonal_apply_ne _ (Ne.symm same)]
  have cancel:coordinates Q g*Q=1:=gram_left_inverse Q g gram lower
  have sq:(coordinates Q g)*(coordinates Q g)ᴴ=d:=by
    change coordinates Q g*(d*Qᴴ)ᴴ=d
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,self,←Matrix.mul_assoc,cancel,Matrix.one_mul]
  have cap:‖d‖≤4:=by
    rw [show d=diagonal (fun i=>(g i:ℂ)⁻¹) by rfl,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤4)).mpr
    intro i
    have pos:0<g i:=lt_of_lt_of_le (by norm_num:(0:ℝ)<1/4) (lower i)
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
    have h:=(inv_le_inv₀ pos (by norm_num:(0:ℝ)<1/4)).mpr (lower i)
    norm_num at h;exact h
  have eq:=Matrix.l2_opNorm_conjTranspose_mul_self (coordinates Q g)ᴴ
  rw [Matrix.conjTranspose_conjTranspose,sq,Matrix.l2_opNorm_conjTranspose] at eq
  nlinarith only [eq,cap,norm_nonneg (coordinates Q g)]

/-- If the two exact Gram-Schmidt families span the incoming factors, the core
recovered from the perturbation is precisely their coefficient matrix, with
the manuscript's constant four. It is independent of the conditioning of the
original, potentially dependent factor lists. -/
theorem recovered_core {n r l:ℕ} (Q:Matrix (Fin n) (Fin r) ℂ) (S:Matrix (Fin n) (Fin l) ℂ)
    (g:Fin r→ℝ) (h:Fin l→ℝ) (M:Matrix (Fin n) (Fin n) ℂ) (K:Matrix (Fin r) (Fin l) ℂ)
    (qg:Qᴴ*Q=diagonal (fun i=>(g i:ℂ))) (sg:Sᴴ*S=diagonal (fun i=>(h i:ℂ)))
    (ql:∀ i,(1/4:ℝ)≤g i) (sl:∀ i,(1/4:ℝ)≤h i) (fac:M=Q*K*Sᴴ):
    coordinates Q g*M*(coordinates S h)ᴴ=K ∧ ‖K‖≤4*‖M‖:=by
  have cq:coordinates Q g*Q=1:=gram_left_inverse Q g qg ql
  have cs:coordinates S h*S=1:=gram_left_inverse S h sg sl
  have csH:Sᴴ*(coordinates S h)ᴴ=1:=by rw [←Matrix.conjTranspose_mul,cs,Matrix.conjTranspose_one]
  have eq:coordinates Q g*M*(coordinates S h)ᴴ=K:=by
    rw [fac,←Matrix.mul_assoc,←Matrix.mul_assoc,cq,Matrix.one_mul,Matrix.mul_assoc,csH,Matrix.mul_one]
  refine ⟨eq,?_⟩
  have rightNorm:‖(coordinates S h)ᴴ‖≤2:=by rw [Matrix.l2_opNorm_conjTranspose];exact coordinates_norm S h sg sl
  calc
    ‖K‖=‖coordinates Q g*M*(coordinates S h)ᴴ‖:=congrArg norm eq.symm
    _≤(‖coordinates Q g‖*‖M‖)*‖(coordinates S h)ᴴ‖:=(Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _≤(2*‖M‖)*2:=mul_le_mul (mul_le_mul_of_nonneg_right (coordinates_norm Q g qg ql) (norm_nonneg M))
      rightNorm (norm_nonneg _) (by positivity)
    _=4*‖M‖:=by ring
end NLARootBatch.FactoredPerturbation
end
