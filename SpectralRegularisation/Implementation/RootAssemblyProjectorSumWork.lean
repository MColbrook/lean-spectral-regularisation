module

public import SpectralRegularisation.MachineFoundation

/-! The projector-sum condition estimate in the proof of Theorem 1.1,
manuscript lines 2288–2300. The balanced basis witnesses an infimum.
Its positive real diagonal scales are used only in the estimate. -/
@[expose] public section
noncomputable section
namespace NLARootAssemblyProjectorSum
open DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

private theorem balance_scale {c r p : ℝ} (hc : 0 ≤ c) (_hr : 0 ≤ r)
    (hp : 0 < p) (h : p^2=c*r) :
    ∃ d : ℝ, 0 < d ∧ c*d^2=p ∧ (d⁻¹)^2*r=p := by
  have hc' : 0 < c := by
    by_contra! hn
    have h0 : c=0 := le_antisymm hn hc
    rw [h0,zero_mul] at h
    nlinarith
  let d:=Real.sqrt (p/c)
  have hd : 0 < d := Real.sqrt_pos.2 (div_pos hp hc')
  have hs : d^2=p/c := Real.sq_sqrt (div_pos hp hc').le
  have h1 : c*d^2=p := by rw [hs];field_simp
  refine ⟨d,hd,h1,?_⟩
  rw [inv_pow,←div_eq_inv_mul,div_eq_iff (ne_of_gt (sq_pos_of_pos hd))]
  apply (mul_left_cancel₀ hc'.ne')
  calc c*r=p^2 := h.symm
       _=c*(p*d^2) := by rw [show c*(p*d^2)=p*(c*d^2) by ring,h1,pow_two]

/-- The optimal eigenbasis condition number is bounded by the sum of the
operator norms of the projectors attached to the returned basis and its dual. -/
theorem conditionNumber_le_sum_projector_norms {n : ℕ} (B X W : CMatrix n)
    (v : Fin n → ℂ) (hxw : X*W=1) (hwx : W*X=1)
    (hb : B=X*Matrix.diagonal v*W) :
    eigenbasisConditionNumber B ≤ ∑ i, ‖basisProjector X W i‖ := by
  classical
  let c (i : Fin n) := ∑ j, ‖X j i‖^2
  let r (i : Fin n) := ∑ j, ‖W i j‖^2
  let p (i : Fin n) := ‖basisProjector X W i‖
  have hex (i : Fin n) : ∃ d : ℝ, 0 < d ∧ c i*d^2=p i ∧ (d⁻¹)^2*r i=p i :=
    balance_scale (Finset.sum_nonneg fun _ _=>sq_nonneg _) (Finset.sum_nonneg fun _ _=>sq_nonneg _)
      (norm_pos_iff.mpr (basisProjector_nonzero X W hwx i)) (basisProjector_square_norm X W i)
  choose d hd hc hr using hex
  let D : CMatrix n:=Matrix.diagonal fun i=>(d i:ℂ)
  let T : CMatrix n:=Matrix.diagonal fun i=>(d i:ℂ)⁻¹
  have hn (i : Fin n) : (d i:ℂ)≠0 := by exact_mod_cast (hd i).ne'
  have dT : D*T=1 := by
    ext i j
    by_cases hij : i=j
    · subst j;simp [D,T,hn]
    · simp [D,T,hij]
  have tD : T*D=1 := mul_eq_one_comm.mp dT
  have comm : D*Matrix.diagonal v=Matrix.diagonal v*D := by
    ext i j
    by_cases hij : i=j
    · subst j;simp [D,mul_comm]
    · simp [D,hij]
  have bw : (X*D)*(T*W)=1 := by rw [Matrix.mul_assoc,←Matrix.mul_assoc D T W,dT,one_mul,hxw]
  have wb : (T*W)*(X*D)=1 := by rw [Matrix.mul_assoc,←Matrix.mul_assoc W X D,hwx,one_mul,tD]
  have bv : B=(X*D)*Matrix.diagonal v*(T*W) := by
    rw [Matrix.mul_assoc X D,comm,Matrix.mul_assoc X,Matrix.mul_assoc,←Matrix.mul_assoc D T W,dT,one_mul]
    simpa only [Matrix.mul_assoc] using hb
  have hF : frobeniusSquared (X*D)=∑ i,p i := by
    unfold frobeniusSquared
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [D,Matrix.mul_diagonal,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (hd i),←Finset.sum_mul,c] using hc i
  have hG : frobeniusSquared (T*W)=∑ i,p i := by
    unfold frobeniusSquared
    apply Finset.sum_congr rfl
    intro i _
    simp only [T,Matrix.diagonal_mul,norm_mul,mul_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (hd i),←Finset.mul_sum]
    exact hr i
  have bX:=operatorNorm_le_frobeniusSqrt (X*D)
  have bW:=operatorNorm_le_frobeniusSqrt (T*W)
  rw [hF] at bX
  rw [hG] at bW
  have h0 : 0 ≤ ∑ i,p i:=Finset.sum_nonneg fun i _=>norm_nonneg _
  refine (conditionNumber_le_given_basis B (X*D) (T*W) v bw wb bv).trans ?_
  exact (mul_le_mul bX bW (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt h0)

/-- Compose the two estimates in the manuscript's uniform-powers paragraph.
The hypothesis on G controls every pair in the actual returned spectrum.
The bound uses the sharp projector sum and the genuine spectral gap. -/
theorem ratio_from_global_bounds {n : ℕ} (hn : 2 ≤ n) (B X W : CMatrix n)
    (v : Fin n → ℂ) (hxw : X*W=1) (hwx : W*X=1)
    (hb : B=X*Matrix.diagonal v*W) (hi : Function.Injective v)
    (δ L C₁ C₂ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hL : 0 < L)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hlog : L ≤ 7+Real.log ((n:ℝ)/δ)/Real.log 2)
    (mass : (∑ i, ‖basisProjector X W i‖) ≤
      C₁*(δ⁻¹)^3*L^((5:ℝ)/2)*(n:ℝ)^((256633:ℝ)/50000))
    (gaps : ∀ i j, i≠j → ‖v i-v j‖⁻¹ ≤
      C₂*δ⁻¹*L^((1:ℝ)/2)*(n:ℝ)^((3053:ℝ)/2000)) :
    let θ : ℝ := 563/75000
    eigenbasisConditionNumber B/spectralGap B ≤
      (C₁*C₂*(7+1/(θ/3)/Real.log 2)^3)*((n:ℝ)/δ)^((20:ℝ)/3) := by
  let e : ℝ := 166479/25000
  let θ : ℝ := 563/75000
  let R : ℝ := (n:ℝ)/δ
  let D : ℝ := (7+1/(θ/3)/Real.log 2)^3
  change _ ≤ C₁*C₂*D*R^((20:ℝ)/3)
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : 0 < (n:ℝ) := zero_lt_one.trans_le hn₁
  have hR₁ : 1 ≤ R := (one_le_div hδ).2 (hδ₁.trans hn₁)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have hq := conditionNumber_le_sum_projector_norms B X W v hxw hwx hb
  obtain ⟨hg,⟨i,j,hij,eq⟩,_⟩:=spectralGap_is_positive_minimum hn B X W v hwx hb hi
  have hpair := gaps i j hij
  rw [←eq] at hpair
  have hp := mul_le_mul (hq.trans mass) hpair (inv_nonneg.mpr hg.le)
    (show 0 ≤ C₁*(δ⁻¹)^3*L^((5:ℝ)/2)*(n:ℝ)^((256633:ℝ)/50000) by positivity)
  have lpow : L^((5:ℝ)/2)*L^((1:ℝ)/2)=L^3 := by
    rw [←Real.rpow_add hL];norm_num
  have npow : (n:ℝ)^((256633:ℝ)/50000)*(n:ℝ)^((3053:ℝ)/2000)=(n:ℝ)^e := by
    rw [←Real.rpow_add hn₀];norm_num [e]
  have d1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ₁
  have dinv : (δ⁻¹)^4 ≤ (δ⁻¹)^e := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le d1 (by norm_num [e])
  have combine : (n:ℝ)^e*(δ⁻¹)^e=R^e := by
    rw [←Real.mul_rpow (by positivity) (by positivity)]
    simp [R,div_eq_mul_inv]
  have lbound : L^3 ≤ D*R^θ :=
    (pow_le_pow_left₀ hL.le hlog 3).trans (log_cube_bound R θ hR₁ (by norm_num [θ]))
  calc
    eigenbasisConditionNumber B/spectralGap B ≤
        (C₁*(δ⁻¹)^3*L^((5:ℝ)/2)*(n:ℝ)^((256633:ℝ)/50000))*
        (C₂*δ⁻¹*L^((1:ℝ)/2)*(n:ℝ)^((3053:ℝ)/2000)) := by simpa only [div_eq_mul_inv] using hp
    _ = C₁*C₂*((n:ℝ)^e*(δ⁻¹)^4)*L^3 := by rw [←npow,←lpow];ring
    _ ≤ C₁*C₂*((n:ℝ)^e*(δ⁻¹)^e)*L^3 := by gcongr
    _ = C₁*C₂*R^e*L^3 := by rw [combine]
    _ ≤ C₁*C₂*R^e*(D*R^θ) := mul_le_mul_of_nonneg_left lbound (by positivity)
    _ = C₁*C₂*D*R^((20:ℝ)/3) := by
      rw [show (20:ℝ)/3=e+θ by norm_num [e,θ],Real.rpow_add hR₀]
      ring

end NLARootAssemblyProjectorSum
end
