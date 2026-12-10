module

public import SpectralRegularisation.Implementation.FiniteExpCoefficientMajorantWork

@[expose] public section

/-! Finite nilpotent Neumann correction of a polynomial inverse jet.
All polynomials here are ghost specifications; there is no inverse opcode. -/
noncomputable section
set_option autoImplicit false
namespace NLAFiniteNeumannCoefficient
open Polynomial NLAPolynomialCoefficientL1 NLAFiniteExpCoefficientMajorant
open scoped BigOperators

def finiteGeom (n : ℕ) (u : ℂ[X]) : ℂ[X] := ∑ j∈Finset.range (n+1),u^j

theorem finiteGeom_identity (n : ℕ) (u : ℂ[X]) :
    (1-u)*finiteGeom n u=1-u^(n+1) := mul_neg_geom_sum u (n+1)

theorem finiteGeom_norm_le_two (n : ℕ) (u : ℂ[X]) (hu : coeffNorm u ≤ 1/2) :
    coeffNorm (finiteGeom n u) ≤ 2 := by
  apply (coeffNorm_sum_le _ _).trans
  exact (Finset.sum_le_sum (fun j _=>coeffNorm_pow_le u j)).trans
    (finite_geometric_le_two (coeffNorm u) (coeffNorm_nonneg u) hu (n+1))

theorem trunc_power_zero (n : ℕ) (u : ℂ[X]) (hu : u.coeff 0=0) :
    PowerSeries.trunc (n+1) ((u^(n+1):ℂ[X]):PowerSeries ℂ)=0 := by
  ext i
  rw [PowerSeries.coeff_trunc]
  split_ifs with hi
  · simpa using NLAFiniteFormalExpSum.coeff_pow_vanish (u:PowerSeries ℂ)
      (by simpa using hu) i (n+1) hi
  · simp

theorem trunc_product_zero_left (n : ℕ) (p q : ℂ[X])
    (hp : PowerSeries.trunc n (p:PowerSeries ℂ)=0) :
    PowerSeries.trunc n ((p*q:ℂ[X]):PowerSeries ℂ)=0 := by
  calc
    PowerSeries.trunc n ((p*q:ℂ[X]):PowerSeries ℂ)=
        PowerSeries.trunc n ((PowerSeries.trunc n (p:PowerSeries ℂ):PowerSeries ℂ)*(q:PowerSeries ℂ)) := by
      simpa using (PowerSeries.trunc_trunc_mul (n:=n) (p:PowerSeries ℂ) (q:PowerSeries ℂ)).symm
    _=0 := by rw [hp];simp

theorem perturbed_inverse_jet (n : ℕ) (F delta invF : ℂ[X])
    (hInv : PowerSeries.trunc (n+1) ((F*invF:ℂ[X]):PowerSeries ℂ)=1)
    (hDelta : delta.coeff 0=0) :
    PowerSeries.trunc (n+1)
      (((F+delta)*(invF*finiteGeom n (-delta*invF)):ℂ[X]):PowerSeries ℂ)=1 := by
  let u : ℂ[X]:=-delta*invF
  let H:=finiteGeom n u
  have hu : u.coeff 0=0 := by simp [u,hDelta,Polynomial.coeff_mul]
  have hPower:=trunc_power_zero n u hu
  have hOld : PowerSeries.trunc (n+1) ((F*invF-1:ℂ[X]):PowerSeries ℂ)=0 := by
    have hCast : ((F*invF-1:ℂ[X]):PowerSeries ℂ)=((F*invF:ℂ[X]):PowerSeries ℂ)-1 := by simp
    rw [hCast,PowerSeries.trunc_sub,hInv,PowerSeries.trunc_one]
    simp
  have hOldMul:=trunc_product_zero_left (n+1) (F*invF-1) H hOld
  have hIdentity : (F+delta)*(invF*H)-1=(F*invF-1)*H-u^(n+1) := by
    calc
      (F+delta)*(invF*H)-1=(F*invF-1)*H+((1-u)*H-1) := by dsimp [u];ring
      _=(F*invF-1)*H-u^(n+1) := by rw [show (1-u)*H=1-u^(n+1) from finiteGeom_identity n u];ring
  have hError : PowerSeries.trunc (n+1) (((F+delta)*(invF*H)-1:ℂ[X]):PowerSeries ℂ)=0 := by
    rw [hIdentity]
    have hCast : (((F*invF-1)*H-u^(n+1):ℂ[X]):PowerSeries ℂ)=
        (((F*invF-1)*H:ℂ[X]):PowerSeries ℂ)-((u^(n+1):ℂ[X]):PowerSeries ℂ) := by simp
    rw [hCast,PowerSeries.trunc_sub,hOldMul,hPower]
    simp
  have hCast : (((F+delta)*(invF*H)-1:ℂ[X]):PowerSeries ℂ)=
      (((F+delta)*(invF*H):ℂ[X]):PowerSeries ℂ)-1 := by simp
  rw [hCast,PowerSeries.trunc_sub,PowerSeries.trunc_one] at hError
  exact sub_eq_zero.mp hError

theorem perturbed_inverse_norm (n : ℕ) (delta invF : ℂ[X])
    (hSmall : coeffNorm (-delta*invF) ≤ 1/2) :
    coeffNorm (invF*finiteGeom n (-delta*invF)) ≤ 2*coeffNorm invF := by
  calc
    coeffNorm (invF*finiteGeom n (-delta*invF)) ≤ coeffNorm invF*coeffNorm (finiteGeom n (-delta*invF)) := coeffNorm_mul_le _ _
    _ ≤ coeffNorm invF*2 := mul_le_mul_of_nonneg_left
      (finiteGeom_norm_le_two n _ hSmall) (coeffNorm_nonneg invF)
    _=2*coeffNorm invF := by ring

end NLAFiniteNeumannCoefficient
end
