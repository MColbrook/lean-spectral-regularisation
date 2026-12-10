module

public import SpectralRegularisation.Implementation.FiniteNeumannCoefficientWork

@[expose] public section

/-! A finite coefficient-majorant construction for the inverse of a reversed
unit-disk root product. The finite products here are ghost polynomials only. -/
noncomputable section
set_option autoImplicit false
namespace NLAFiniteRootInverseCoefficient
open Polynomial NLAPolynomialCoefficientL1 NLAFiniteExpCoefficientMajorant
  NLAFiniteNeumannCoefficient
open scoped BigOperators

def rootInverseJet {k : ℕ} (n : ℕ) (a : Fin k→ℂ) : ℂ[X] :=
  PowerSeries.trunc (n+1) ((∏ i,finiteGeom n (C (a i)*X):ℂ[X]):PowerSeries ℂ)

theorem trunc_mul_normalize (n : ℕ) (p q : ℂ[X]) :
    PowerSeries.trunc n ((p*q:ℂ[X]):PowerSeries ℂ)=
      PowerSeries.trunc n ((PowerSeries.trunc n (p:PowerSeries ℂ):PowerSeries ℂ)*
        (PowerSeries.trunc n (q:PowerSeries ℂ):PowerSeries ℂ)) := by
  calc
    PowerSeries.trunc n ((p*q:ℂ[X]):PowerSeries ℂ)=
        PowerSeries.trunc n ((PowerSeries.trunc n (p:PowerSeries ℂ):PowerSeries ℂ)*(q:PowerSeries ℂ)) := by
      simpa using (PowerSeries.trunc_trunc_mul (n:=n) (p:PowerSeries ℂ) (q:PowerSeries ℂ)).symm
    _=PowerSeries.trunc n ((PowerSeries.trunc n (p:PowerSeries ℂ):PowerSeries ℂ)*
        (PowerSeries.trunc n (q:PowerSeries ℂ):PowerSeries ℂ)) :=
      (PowerSeries.trunc_mul_trunc _ _).symm

theorem trunc_product_one {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι→ℂ[X])
    (h : ∀ i∈s,PowerSeries.trunc (n+1) (f i:PowerSeries ℂ)=1) :
    PowerSeries.trunc (n+1) ((∏ i∈s,f i:ℂ[X]):PowerSeries ℂ)=1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,trunc_mul_normalize]
    rw [h i (Finset.mem_insert_self _ _),ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))]
    simp

theorem linear_geom_inverse (n : ℕ) (a : ℂ) :
    PowerSeries.trunc (n+1) (((1-C a*X)*finiteGeom n (C a*X):ℂ[X]):PowerSeries ℂ)=1 := by
  rw [finiteGeom_identity]
  have hp:=trunc_power_zero n (C a*X) (by simp)
  have hCast : ((1-(C a*X)^(n+1):ℂ[X]):PowerSeries ℂ)=
      1-(((C a*X)^(n+1):ℂ[X]):PowerSeries ℂ) := by simp
  rw [hCast,PowerSeries.trunc_sub,PowerSeries.trunc_one,hp]
  simp

theorem rootInverseJet_correct {k : ℕ} (n : ℕ) (a : Fin k→ℂ) :
    PowerSeries.trunc (n+1)
      (((∏ i,(1-C (a i)*X))*rootInverseJet n a:ℂ[X]):PowerSeries ℂ)=1 := by
  have h:=trunc_product_one n Finset.univ
    (fun i : Fin k=>(1-C (a i)*X)*finiteGeom n (C (a i)*X))
    (fun i _=>linear_geom_inverse n (a i))
  rw [Finset.prod_mul_distrib] at h
  unfold rootInverseJet
  have he:=PowerSeries.trunc_mul_trunc (n:=n+1)
    ((∏ i : Fin k,(1-C (a i)*X):ℂ[X]):PowerSeries ℂ)
    ((∏ i : Fin k,finiteGeom n (C (a i)*X):ℂ[X]):PowerSeries ℂ)
  simpa using he.trans (by simpa using h)

theorem undo_half_scale_norm (n : ℕ) (p : ℂ[X]) (hp : p.natDegree ≤ n) :
    coeffNorm p ≤ 2^n*coeffNorm (p.comp (C (1/2:ℂ)*X)) := by
  let q:=C ((2:ℂ)^n)*p.comp (C (1/2:ℂ)*X)
  have h : coeffNorm p ≤ coeffNorm q := by
    apply coeffNorm_le_of_coeff_le
    intro j
    by_cases hj : j ≤ n
    · have hscale : (1:ℝ) ≤ 2^n*(1/2:ℝ)^j := by
        calc
          (1:ℝ)=2^j*(1/2:ℝ)^j := by rw [←mul_pow];norm_num
          _ ≤ 2^n*(1/2:ℝ)^j := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
      change ‖p.coeff j‖ ≤ ‖(C ((2:ℂ)^n)*p.comp (C (1/2:ℂ)*X)).coeff j‖
      rw [coeff_C_mul,comp_C_mul_X_coeff]
      simp only [norm_mul,norm_pow]
      norm_num
      nlinarith [norm_nonneg (p.coeff j)]
    · have hz : p.coeff j=0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (lt_of_not_ge hj))
      rw [hz]
      simpa only [norm_zero] using norm_nonneg (q.coeff j)
  dsimp only [q] at h
  rw [coeffNorm_C_mul,norm_pow] at h
  norm_num at h
  exact h

theorem half_scale_trunc (n : ℕ) (p : ℂ[X]) :
    (PowerSeries.trunc n (p:PowerSeries ℂ)).comp (C (1/2:ℂ)*X)=
      PowerSeries.trunc n ((p.comp (C (1/2:ℂ)*X):ℂ[X]):PowerSeries ℂ) := by
  ext j
  by_cases hj : j<n <;> simp [comp_C_mul_X_coeff,PowerSeries.coeff_trunc,hj]

theorem linear_geom_half_norm (n : ℕ) (a : ℂ) (ha : ‖a‖ ≤ 1) :
    coeffNorm ((finiteGeom n (C a*X)).comp (C (1/2:ℂ)*X)) ≤ 2 := by
  have hcomp : (finiteGeom n (C a*X)).comp (C (1/2:ℂ)*X)=
      finiteGeom n (C (a*(1/2))*X) := by
    simp only [finiteGeom,sum_comp,pow_comp,mul_comp,C_comp,X_comp]
    simp only [map_mul,mul_assoc]
  rw [hcomp]
  apply finiteGeom_norm_le_two
  rw [coeffNorm_C_mul,coeffNorm_X,mul_one,norm_mul]
  norm_num
  linarith

theorem root_geom_half_norm {k : ℕ} (n : ℕ) (a : Fin k→ℂ)
    (ha : ∀ i,‖a i‖ ≤ 1) :
    coeffNorm ((∏ i,finiteGeom n (C (a i)*X)).comp (C (1/2:ℂ)*X)) ≤ 2^k := by
  rw [prod_comp]
  apply (coeffNorm_prod_le _ _).trans
  simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (fun _ _=>coeffNorm_nonneg _)
    (fun i _=>linear_geom_half_norm n (a i) (ha i))

theorem rootInverseJet_norm {k : ℕ} (n : ℕ) (a : Fin k→ℂ)
    (ha : ∀ i,‖a i‖ ≤ 1) : coeffNorm (rootInverseJet n a) ≤ 2^(n+k) := by
  have hd : (rootInverseJet n a).natDegree ≤ n :=
    Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ n)
  calc
    coeffNorm (rootInverseJet n a) ≤ 2^n*coeffNorm ((rootInverseJet n a).comp (C (1/2:ℂ)*X)) :=
      undo_half_scale_norm n _ hd
    _ ≤ 2^n*2^k := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold rootInverseJet
      rw [half_scale_trunc]
      exact (trunc_norm_le _ _).trans (root_geom_half_norm n a ha)
    _=2^(n+k) := (pow_add _ _ _).symm

end NLAFiniteRootInverseCoefficient
end
