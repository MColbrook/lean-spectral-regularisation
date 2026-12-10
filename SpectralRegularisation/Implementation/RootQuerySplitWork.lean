module

public import SpectralRegularisation.Implementation.RootCircleNormalizationMathWork
public import SpectralRegularisation.Implementation.RootPrecisionProgramWork
public import SpectralRegularisation.Implementation.AnnulusCountNormalizedOutcomeWork

@[expose] public section

/-! Finite geometric promises supplied by the actual successful query.
Root occurrences retain their index labels, including multiplicity. The
normalization and finite-product APIs are reused; no root list or separation
oracle is added to the executable polynomial input. This mathematical bridge
does not execute factor recovery or a recursive child. -/
noncomputable section
set_option autoImplicit false
namespace NLARootQuerySplit
open Polynomial DeterministicSpectralRegularisation NLARootRadiusEndpoints
  NLAAnnulusQueryNumerics NLARootCircleNormalizationMath NLARootPrecisionProgram
open scoped BigOperators Classical

def normalizedRoots {m : ℕ} (roots : Fin m → ℂ) (centre : ℂ) (radius : ℝ) (i : Fin m) : ℂ :=
  (roots i-centre)/(radius:ℂ)

theorem threshold_upper (B : ℕ) : threshold B ≤ (1:ℝ)/8 := by
  have h : (1/2:ℝ)^(B+3) ≤ (1/2:ℝ)^3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  norm_num at h
  exact h

theorem four_threshold (B : ℕ) : 4*threshold B=(1/2:ℝ)^B/2 := by
  unfold threshold
  rw [pow_add]
  norm_num
  ring

theorem separation_scaled_lower (m : ℕ) (hm : 2 ≤ m) :
    1 ≤ (2:ℝ)^22*(m:ℝ)*separationFraction m := by
  have hmR : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h:=(div_le_iff₀ hmR).mp (separationFraction_lower m hm)
  norm_num at h ⊢
  nlinarith

theorem root_occurs {m : ℕ} (roots : Fin m → ℂ) (p : ℂ[X])
    (hFactor : p=∏ i,(X-C (roots i))) (z : ℂ) (hz : p.IsRoot z) :
    ∃ i,z=roots i := by
  have hZero : ∏ i,(z-roots i)=0 := by
    simpa only [IsRoot,hFactor,eval_prod,eval_sub,eval_X,eval_C] using hz
  obtain ⟨i,_,hi⟩:=Finset.prod_eq_zero_iff.mp hZero
  exact ⟨i,sub_eq_zero.mp hi⟩

theorem normalizedRoots_norm {m : ℕ} (roots : Fin m → ℂ) (centre : ℂ)
    (radius : ℝ) (hr : 0 < radius) (i : Fin m) :
    ‖normalizedRoots roots centre radius i‖=‖roots i-centre‖/radius := by
  simp [normalizedRoots,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]

theorem normalizedCircle_rootProduct {m : ℕ} (roots : Fin m → ℂ) (centre : ℂ)
    (radius : ℝ) (hr : radius≠0) :
    normalizedCircle m centre radius (∏ i,(X-C (roots i)))=
      ∏ i,(X-C (normalizedRoots roots centre radius i)) := by
  have hrC : (radius:ℂ)≠0 := by exact_mod_cast hr
  have hScaleR : (radius⁻¹)^m*radius^m=(1:ℝ) := by
    rw [←mul_pow,inv_mul_cancel₀ hr,one_pow]
  have hScale : (((radius⁻¹)^m:ℝ):ℂ)*(radius:ℂ)^m=1 := by exact_mod_cast hScaleR
  apply Polynomial.funext
  intro z
  rw [normalizedCircle_eval,eval_prod]
  simp only [eval_sub,eval_X,eval_C]
  have hTerm (i : Fin m) : centre+(radius:ℂ)*z-roots i=
      (radius:ℂ)*(z-normalizedRoots roots centre radius i) := by
    unfold normalizedRoots
    field_simp
    <;> ring
  simp_rw [hTerm]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [←mul_assoc,hScale,one_mul]
  simp only [eval_prod,eval_sub,eval_X,eval_C]

theorem circle_recovery_promises {m k B : ℕ} (hm : 2 ≤ m) (roots : Fin m → ℂ)
    (centre : ℂ) (radius : ℝ) (hr : 0 < radius) (hCentre : ‖centre‖ ≤ 13)
    (hCap : radius < max (1+‖centre‖) (4*threshold B))
    (hInside : ∀ i : Fin m,i.val < k → ‖roots i-centre‖ ≤ (1-separationFraction m)*radius)
    (hOutside : ∀ i : Fin m,k ≤ i.val → (1+separationFraction m)*radius ≤ ‖roots i-centre‖)
    (hEquiv : Nonempty ({i : Fin m // ‖roots i-centre‖ < radius} ≃ Fin k)) :
    radius ≤ 16 ∧ 0 < separationFraction m ∧ separationFraction m < 1 ∧
      1 ≤ (2:ℝ)^22*(m:ℝ)*separationFraction m ∧
      (∀ i : Fin m,i.val < k → ‖normalizedRoots roots centre radius i‖ ≤ 1-separationFraction m) ∧
      (∀ i : Fin m,k ≤ i.val → 1+separationFraction m ≤ ‖normalizedRoots roots centre radius i‖) ∧
      Nonempty ({i : Fin m // ‖normalizedRoots roots centre radius i‖ < 1} ≃ Fin k) := by
  have hRBound : radius ≤ 16 := by
    have hT:=threshold_upper B
    have hMax : max (1+‖centre‖) (4*threshold B) ≤ 16 := max_le (by linarith) (by linarith)
    exact hCap.le.trans hMax
  refine ⟨hRBound,separationFraction_positive m hm,separationFraction_lt_one m hm,
    separation_scaled_lower m hm,?_,?_,?_⟩
  · intro i hi
    rw [normalizedRoots_norm roots centre radius hr i]
    exact (div_le_iff₀ hr).mpr (hInside i hi)
  · intro i hi
    rw [normalizedRoots_norm roots centre radius hr i]
    exact (le_div_iff₀ hr).mpr (hOutside i hi)
  · obtain ⟨e⟩:=hEquiv
    have hIff (i : Fin m) : ‖normalizedRoots roots centre radius i‖ < 1 ↔ ‖roots i-centre‖ < radius := by
      rw [normalizedRoots_norm roots centre radius hr i,div_lt_iff₀ hr,one_mul]
    let f : {i : Fin m // ‖normalizedRoots roots centre radius i‖ < 1} ≃
        {i : Fin m // ‖roots i-centre‖ < radius} :=
      {toFun:=fun i => ⟨i.val,(hIff i.val).mp i.property⟩
       invFun:=fun i => ⟨i.val,(hIff i.val).mpr i.property⟩
       left_inv:=fun _ => rfl
       right_inv:=fun _ => rfl}
    exact ⟨f.trans e⟩

theorem circle_all_roots_gap {m k : ℕ} (roots : Fin m → ℂ) (p : ℂ[X])
    (hFactor : p=∏ i,(X-C (roots i))) (centre : ℂ) (radius : ℝ) (hr : 0 < radius)
    (hInside : ∀ i : Fin m,i.val < k → ‖roots i-centre‖ ≤ (1-separationFraction m)*radius)
    (hOutside : ∀ i : Fin m,k ≤ i.val → (1+separationFraction m)*radius ≤ ‖roots i-centre‖) :
    ∀ z : ℂ,(normalizedCircle m centre radius p).IsRoot z →
      ‖z‖ ≤ 1-separationFraction m ∨ 1+separationFraction m ≤ ‖z‖ := by
  apply normalizedCircle_gap m centre radius (separationFraction m) hr p
  intro z hz
  obtain ⟨i,rfl⟩:=root_occurs roots p hFactor z hz
  by_cases hi : i.val < k
  · exact Or.inl (hInside i hi)
  · exact Or.inr (hOutside i (by omega))

theorem cluster_recovery_promises {m k b : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (roots : Fin m → ℂ) (hUnit : ∀ i,‖roots i‖ ≤ 1) (centre : ℂ) (radius : ℝ)
    (hRadius : radius < 4*threshold (precisionB m b))
    (hInside : ∀ i : Fin m,i.val < k → ‖roots i-centre‖ < radius) :
    ‖centre‖ < 2 ∧ ∀ i : Fin m,i.val < k →
      ‖roots i-centre‖ ≤ (1/2:ℝ)^(b+20*m+20)/2 := by
  let i : Fin m:=⟨0,by omega⟩
  have hClose := hInside i (by dsimp [i];omega)
  have hC : ‖centre‖ ≤ ‖roots i-centre‖+1 := by
    calc
      ‖centre‖ = ‖(centre-roots i)+roots i‖ := by simp
      _ ≤ ‖centre-roots i‖+‖roots i‖ := norm_add_le _ _
      _ ≤ ‖centre-roots i‖+1 := by linarith [hUnit i]
      _ = ‖roots i-centre‖+1 := by rw [norm_sub_rev]
  have hT:=threshold_upper (precisionB m b)
  refine ⟨by linarith,?_⟩
  intro j hj
  have h:=(hInside j hj).trans hRadius
  rw [four_threshold,precisionB] at h
  exact h.le

end NLARootQuerySplit
end
