module

public import SpectralRegularisation.Implementation.FiniteRootInverseCoefficientWork
public import SpectralRegularisation.Implementation.NewtonDivisionRefinementWork
public import SpectralRegularisation.Implementation.FactorCoefficientGeometryWork

@[expose] public section

/-! Coefficient error of actual monic division, through its checked reversal
identity. Local inverse-jet premises are mathematical and are later discharged
by the finite root/Neumann construction; no execution witness is an input. -/
noncomputable section
set_option autoImplicit false
namespace NLAMonicQuotientCoefficientError
open Polynomial NLAPolynomialCoefficientL1 NLAFiniteExpCoefficientMajorant
  NLAFactorCoefficientGeometry NLANewtonReciprocal
open scoped BigOperators

theorem jet_eq_truncate (n : ℕ) (p : ℂ[X]) :
    PowerSeries.trunc n (p:PowerSeries ℂ)=truncate n p := by
  ext i
  simp [PowerSeries.coeff_trunc,truncate_coeff]

theorem precision_of_jet (n : ℕ) (p h : ℂ[X])
    (hInv : PowerSeries.trunc n ((p*h:ℂ[X]):PowerSeries ℂ)=1) : ReciprocalPrecision n p h := by
  apply (Polynomial.X_pow_dvd_iff).mpr
  intro i hi
  have he:=(congrArg (fun q : ℂ[X]=>q.coeff i) hInv)
  have hc : (p*h).coeff i=(1:ℂ[X]).coeff i := by
    rw [PowerSeries.coeff_trunc,if_pos hi,Polynomial.coeff_coe] at he
    exact he
  simp only [coeff_sub,hc,sub_self]

theorem jet_inverse_action (n : ℕ) (A G H : ℂ[X])
    (hInv : PowerSeries.trunc n ((A*H:ℂ[X]):PowerSeries ℂ)=1) :
    PowerSeries.trunc n ((A*G*H:ℂ[X]):PowerSeries ℂ)=PowerSeries.trunc n (G:PowerSeries ℂ) := by
  calc
    PowerSeries.trunc n ((A*G*H:ℂ[X]):PowerSeries ℂ)=
        PowerSeries.trunc n ((((A*H)*G:ℂ[X])):PowerSeries ℂ) := by congr 1;congr 1;ring
    _=PowerSeries.trunc n ((PowerSeries.trunc n ((A*H:ℂ[X]):PowerSeries ℂ):PowerSeries ℂ)*(G:PowerSeries ℂ)) := by
      simpa using (PowerSeries.trunc_trunc_mul (n:=n) ((A*H:ℂ[X]):PowerSeries ℂ) (G:PowerSeries ℂ)).symm
    _=PowerSeries.trunc n (G:PowerSeries ℂ) := by rw [hInv];simp

theorem jet_quotient_error (n : ℕ) (F G A H : ℂ[X])
    (hInv : PowerSeries.trunc n ((A*H:ℂ[X]):PowerSeries ℂ)=1) :
    coeffNorm (PowerSeries.trunc n ((F*G*H:ℂ[X]):PowerSeries ℂ)-PowerSeries.trunc n (G:PowerSeries ℂ)) ≤
      coeffNorm (F-A)*coeffNorm G*coeffNorm H := by
  have he : F*G*H=(F-A)*G*H+A*G*H := by ring
  rw [he]
  have hCast : (((F-A)*G*H+A*G*H:ℂ[X]):PowerSeries ℂ)=
      (((F-A)*G*H:ℂ[X]):PowerSeries ℂ)+((A*G*H:ℂ[X]):PowerSeries ℂ) := by simp
  rw [hCast,map_add,jet_inverse_action n A G H hInv,add_sub_cancel_right]
  exact (trunc_norm_le _ _).trans ((coeffNorm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (coeffNorm_mul_le _ _) (coeffNorm_nonneg H)))

theorem actual_monic_quotient_error (m : ℕ) (p q F G H : ℂ[X])
    (hq : q.Monic) (hqDegree : q.natDegree ≤ m) (hp : p.degree < ((m+1:ℕ):WithBot ℕ))
    (hModel : Polynomial.reflect m p=F*G)
    (hG : G.degree < ((m-q.natDegree+1:ℕ):WithBot ℕ))
    (hInv : PowerSeries.trunc (m-q.natDegree+1) ((q.reverse*H:ℂ[X]):PowerSeries ℂ)=1) :
    coeffNorm (p /ₘ q-Polynomial.reflect (m-q.natDegree) G) ≤
      coeffNorm (F-q.reverse)*coeffNorm G*coeffNorm H := by
  let n:=m-q.natDegree
  have hD : m+1-q.natDegree=n+1 := by dsimp [n];omega
  have hD0 : m+1-q.natDegree-1=n := by dsimp [n];omega
  have hPrecision : ReciprocalPrecision (m+1-q.natDegree) q.reverse H := by
    rw [hD]
    exact precision_of_jet (n+1) _ _ hInv
  have hQuotient : Polynomial.reflect n (truncate (n+1) (Polynomial.reflect m p*H))=p /ₘ q := by
    have he:=NLANewtonDivisionRefinement.quotient_from_reciprocal_precision (m+1) p q H hq
      (by omega) hp hPrecision
    simpa only [hD,hD0,Nat.add_sub_cancel_right] using he
  have hGJet : PowerSeries.trunc (n+1) (G:PowerSeries ℂ)=G := by
    rw [jet_eq_truncate]
    exact truncate_eq_self (n+1) G hG
  have he:=jet_quotient_error (n+1) F G q.reverse H hInv
  rw [←hModel,hGJet,jet_eq_truncate] at he
  rw [←hQuotient,←reflect_sub,coeffNorm_reflect]
  exact he

end NLAMonicQuotientCoefficientError
end
