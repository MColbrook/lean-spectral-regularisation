module

public import SpectralRegularisation.Implementation.RootGeneralCandidatePhysicalAuxiliaryWork

@[expose] public section

/-! Quantitative stability of the charpoly discriminant under the paper's
matched root correction. We compare all n(n−1) ordered root differences,
and charge their combined relative loss once via Bernoulli's inequality.
The product and similarity identities below are from the existing
RootDifferenceDiscriminantWork and SpectralWork proofs. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors
open scoped BigOperators Matrix.Norms.L2Operator

theorem retained_power (a : ℝ) (h1 : a≤1) (m : ℕ) :
    1-(m:ℝ)*a ≤ (1-a)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ]
    have mul:=mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h1)
    nlinarith only [mul,mul_nonneg (Nat.cast_nonneg m) (sq_nonneg a)]

theorem matched_relative_gap {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ)
    (η : ℝ) (hη : η≤1) (fine : ∀ j,‖z j-D.μ j‖ ≤ η*D.H⁻¹^(100*n)) {i j : Fin n} (hne : i≠j) :
    (1-(1/10:ℝ)*D.H⁻¹)*‖D.μ i-D.μ j‖ ≤ ‖z i-z j‖ := by
  have hH : 0<D.H:=by linarith [D.H_large]
  have hp:=inv_pos.mpr hH
  have hs : D.H⁻¹≤(1/100:ℝ) := by
    simpa only [one_div] using (inv_le_inv₀ hH (by norm_num : (0:ℝ)<100)).mpr D.H_large
  have gd : 0<‖D.μ i-D.μ j‖:=norm_pos_iff.mpr (sub_ne_zero.mpr (fun h=>hne (current_roots_injective D h)))
  have gap : D.H⁻¹≤‖D.μ i-D.μ j‖:=(inv_le_comm₀ gd hH).mp (D.gaps i j hne)
  have cube : D.H⁻¹^(100*n) ≤ D.H⁻¹^3 :=
    pow_le_pow_of_le_one hp.le (by linarith) (by have:=D.dimension;omega)
  have close (k : Fin n) : ‖z k-D.μ k‖ ≤ D.H⁻¹^3 := by
    apply (fine k).trans
    have cut:=mul_le_mul_of_nonneg_right hη (pow_nonneg hp.le (100*n))
    simpa only [one_mul] using cut.trans (by simpa only [one_mul] using cube)
  have total : ‖D.μ i-D.μ j‖ ≤ ‖z i-z j‖+2*D.H⁻¹^3 := by
    calc
      _ = ‖(D.μ i-z i)+(z i-z j)+(z j-D.μ j)‖ := by congr 1;ring
      _ ≤ (‖D.μ i-z i‖+‖z i-z j‖)+‖z j-D.μ j‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by rw [norm_sub_rev (D.μ i) (z i)];linarith [close i,close j]
  have d3:=mul_le_mul_of_nonneg_right hs (sq_nonneg D.H⁻¹)
  have useGap:=mul_le_mul_of_nonneg_left gap (by positivity : 0≤D.H⁻¹)
  nlinarith only [total,d3,useGap,sq_nonneg D.H⁻¹]

theorem matched_discriminant {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ)
    (η : ℝ) (hη : η≤1) (fine : ∀ j,‖z j-D.μ j‖ ≤ η*D.H⁻¹^(100*n)) :
    (9/10:ℝ)*‖rootDifferenceDiscriminant D.μ‖ ≤ ‖rootDifferenceDiscriminant z‖ := by
  classical
  let a : ℝ:=(1/10:ℝ)*D.H⁻¹
  have hH : 0<D.H:=by linarith [D.H_large]
  have ah : a≤1 := by
    have h:=inv_le_one_of_one_le₀ (by linarith [D.H_large] : 1≤D.H)
    dsimp only [a];linarith
  have hr : 0≤1-a:=by linarith
  let P (u : Fin n→ℂ) (i : Fin n):= ∏ j ∈ Finset.univ.erase i, ‖u i-u j‖
  have peq (u : Fin n→ℂ) : (∏ i,P u i)=‖rootDifferenceDiscriminant u‖ := by
    have h:=congrArg norm (off_diagonal_root_product u)
    simpa only [P,norm_prod,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] using h
  have row (i : Fin n) : (1-a)^(n-1)*P D.μ i ≤ P z i := by
    calc
      _ = ∏ j ∈ Finset.univ.erase i, ((1-a)*‖D.μ i-D.μ j‖) := by
        rw [Finset.prod_mul_distrib]
        simp [P]
      _ ≤ _ := by
        apply Finset.prod_le_prod₀
        · intro j hj;exact mul_nonneg hr (norm_nonneg _)
        · intro j hj;exact matched_relative_gap D z η hη fine (Finset.ne_of_mem_erase hj).symm
  have pair : (1-a)^(n*(n-1))*‖rootDifferenceDiscriminant D.μ‖ ≤ ‖rootDifferenceDiscriminant z‖ := by
    rw [←peq D.μ,←peq z]
    calc
      _ = ∏ i : Fin n,((1-a)^(n-1)*P D.μ i) := by
        rw [Finset.prod_mul_distrib]
        simp [←pow_mul,Nat.mul_comm]
      _ ≤ _ := by
        apply Finset.prod_le_prod₀
        · intro i hi;exact mul_nonneg (pow_nonneg hr _) (Finset.prod_nonneg (fun _ _=>norm_nonneg _))
        · intro i hi;exact row i
  have nd : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by have:=D.dimension;omega)
  have cap : ((n*(n-1):ℕ):ℝ) ≤ D.H := by
    calc
      _ ≤ (n:ℝ)^2 := by exact_mod_cast (show n*(n-1)≤n^2 by rw [pow_two];exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ ≤ (n:ℝ)^4 := pow_le_pow_right₀ nd (by decide)
      _ ≤ D.H := D.dimension_H
  have uq:=mul_le_mul_of_nonneg_right cap (inv_pos.mpr hH).le
  rw [mul_inv_cancel₀ hH.ne'] at uq
  have retained : (9/10:ℝ)≤(1-a)^(n*(n-1)) := by
    apply (le_trans _ (retained_power a ah _))
    dsimp only [a]
    linarith
  exact (mul_le_mul_of_nonneg_right retained (norm_nonneg _)).trans pair

theorem corrected_discriminant {n r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ)
    (η : ℝ) (hη : η≤1) (fine : ∀ j,‖z j-D.μ j‖ ≤ η*D.H⁻¹^(100*n))
    (Δ X W : CMatrix n) (inv : W*X=1) (diag : D.B+Δ=X*diagonal z*W) :
    (9/10:ℝ)*‖D.B.charpoly.discr‖ ≤ ‖(D.B+Δ).charpoly.discr‖ := by
  have hn : 1≤n:=by have:=D.dimension;omega
  rw [charpoly_discriminant_eq_root_differences hn D.B D.μ D.factor,
    charpoly_discriminant_eq_root_differences hn (D.B+Δ) z (charpoly_of_diagonalization _ _ _ _ inv diag)]
  exact matched_discriminant D z η hη fine

end NLARootGeneralGenerator
end
