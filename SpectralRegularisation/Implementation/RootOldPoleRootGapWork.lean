module

public import SpectralRegularisation.Implementation.RootOldPoleInitialBoundsWork

@[expose] public section

/-! Discriminant magnitude controls every distinct root distance.
The full ordered n(n-1) product is retained; repeated-root inputs are
allowed in the upper estimate and excluded only by a positive lower bound. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleRootGap
open DeterministicSpectralRegularisation Matrix Polynomial
open scoped BigOperators Matrix.Norms.L2Operator

theorem prod_selected_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (a : ι) (ha : a∈s) (M : ℝ) (hM : 0 ≤ M)
    (h0 : ∀ i∈s,0 ≤ f i) (hBound : ∀ i∈s,f i ≤ M) :
    ∏ i∈s,f i ≤ f a*M^(s.card-1) := by
  have hOther : (∏ i∈s.erase a,f i) ≤ M^(s.card-1) := by
    calc
      _ ≤ ∏ _i∈s.erase a,M := by
        apply Finset.prod_le_prod₀
        · intro i hi;exact h0 i (Finset.mem_of_mem_erase hi)
        · intro i hi;exact hBound i (Finset.mem_of_mem_erase hi)
      _=_ := by simp [Finset.card_erase_of_mem ha]
  rw [←Finset.mul_prod_erase s f ha]
  exact mul_le_mul_of_nonneg_left hOther (h0 a ha)

theorem root_difference_selected_upper {n : ℕ} (hn : 2 ≤ n)
    (values : Fin n → ℂ) (hValues : ∀ i,‖values i‖ ≤ 2) (i j : Fin n) (hij : i≠j) :
    ‖rootDifferenceDiscriminant values‖ ≤ ‖values i-values j‖*(4:ℝ)^(n*(n-1)) := by
  classical
  let row : Fin n → ℝ := fun a=>∏ b∈Finset.univ.erase a,‖values a-values b‖
  have hDifference (a b : Fin n) : ‖values a-values b‖ ≤ (4:ℝ) :=
    (norm_sub_le _ _).trans (by linarith only [hValues a,hValues b])
  have hRow0 (a : Fin n) : 0 ≤ row a := Finset.prod_nonneg (fun _ _=>norm_nonneg _)
  have hRow (a : Fin n) : row a ≤ (4:ℝ)^(n-1) := by
    calc
      _ ≤ ∏ _b∈(Finset.univ : Finset (Fin n)).erase a,(4:ℝ) := by
        apply Finset.prod_le_prod₀
        · intro b _;exact norm_nonneg _
        · intro b _;exact hDifference a b
      _=_ := by simp
  have hSelected : row i ≤ ‖values i-values j‖*(4:ℝ)^(n-2) := by
    have h:=prod_selected_bound ((Finset.univ : Finset (Fin n)).erase i)
      (fun b=>‖values i-values b‖) j (by simp [hij.symm]) 4 (by norm_num)
      (fun _ _=>norm_nonneg _) (fun b _=>hDifference i b)
    simpa only [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,
      Fintype.card_fin,Nat.sub_sub] using h
  have hNorm:=congrArg norm (off_diagonal_root_product values)
  simp only [norm_prod,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at hNorm
  have hTotal:=prod_selected_bound (Finset.univ : Finset (Fin n)) row i (Finset.mem_univ i)
    ((4:ℝ)^(n-1)) (by positivity) (fun a _=>hRow0 a) (fun a _=>hRow a)
  have hExponent : n-2+(n-1)*(n-1) ≤ n*(n-1) := by
    have hSub : n=n-1+1 := by omega
    have hSmall : n-2 ≤ n-1 := by omega
    nlinarith only [hSub,hSmall]
  calc
    _=∏ a : Fin n,row a := hNorm.symm
    _ ≤ row i*((4:ℝ)^(n-1))^(n-1) := by simpa only [Finset.card_univ,Fintype.card_fin] using hTotal
    _ ≤ (‖values i-values j‖*(4:ℝ)^(n-2))*((4:ℝ)^(n-1))^(n-1) :=
      mul_le_mul_of_nonneg_right hSelected (by positivity)
    _=‖values i-values j‖*(4:ℝ)^(n-2+(n-1)*(n-1)) := by simp only [pow_add,pow_mul];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hExponent) (norm_nonneg _)

theorem charpoly_root_gap_lower {n : ℕ} (hn : 2 ≤ n) (B : CMatrix n)
    (values : Fin n → ℂ) (hFactor : B.charpoly=∏ i,(X-C (values i)))
    (hValues : ∀ i,‖values i‖ ≤ 2) (G0 : ℝ) (hLower : G0 ≤ ‖B.charpoly.discr‖)
    (i j : Fin n) (hij : i≠j) : G0/(4:ℝ)^(n*(n-1)) ≤ ‖values i-values j‖ := by
  have hUpper:=root_difference_selected_upper hn values hValues i j hij
  rw [←charpoly_discriminant_eq_root_differences (by omega : 1 ≤ n) B values hFactor] at hUpper
  exact (div_le_iff₀ (by positivity : (0:ℝ)<(4:ℝ)^(n*(n-1)))).mpr (hLower.trans hUpper)

end NLARootOldPoleRootGap
end
