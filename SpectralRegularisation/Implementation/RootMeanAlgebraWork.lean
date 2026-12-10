module

public import SpectralRegularisation.Implementation.RootShellMassWork
public import SpectralRegularisation.Implementation.ThreeShellDisplacementWork

@[expose] public section

/-! The small-degree starting centre comes from the ordinary subleading
coefficient. Reuses Mathlib's prod_X_sub_C_coeff_card_pred (BigOperators.lean)
and the checked three-shell geometry. These are algebraic/geometric facts;
the charged coefficient-reader and three-query controller are separate. -/
noncomputable section
namespace NLARootMeanAlgebra
open Polynomial NLARootShellMass NLAThreeShellGeometry NLAThreeShellWidth
open scoped BigOperators

theorem sum_eq_negative_subleading {m : ℕ} (p : ℂ[X]) (a : Fin m → ℂ)
    (hm : 0 < m) (hFactor : p=∏ i, (X-C (a i))) :
    (∑ i, a i)= -p.coeff (m-1) := by
  have hc : p.coeff (m-1)= -(∑ i, a i) := by
    rw [hFactor]
    simpa using Polynomial.prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin m)) a
      (by simpa only [Finset.card_univ,Fintype.card_fin] using hm)
  simpa only [neg_neg] using congrArg Neg.neg hc.symm

theorem mean_eq_subleading {m : ℕ} (p : ℂ[X]) (a : Fin m → ℂ)
    (hm : 0 < m) (hFactor : p=∏ i, (X-C (a i))) :
    rootMean a= -p.coeff (m-1)/(m:ℂ) := by
  unfold rootMean
  rw [sum_eq_negative_subleading p a hm hFactor]

theorem mean_norm_le_one {m : ℕ} (a : Fin m → ℂ) (hm : 0 < m)
    (hUnit : ∀ i, ‖a i‖ ≤ 1) : ‖rootMean a‖ ≤ 1 := by
  simpa only [sub_zero] using mean_in_common_disk a hm 0 1 (by simpa only [sub_zero] using hUnit)

theorem three_shells_at_mean_impossible {m : ℕ} (a : Fin m → ℂ) (hm : 0 < m)
    (r ε l0 l1 u1 l2 u2 : ℝ) (hr : 0 < r) (hε : 0 ≤ ε) (hSmall : ε ≤ 1/1600)
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2)
    (hw0 : r ≤ (1+ε)*l0) (hw1 : u1 ≤ (1+ε)*l1) (hw2 : u2 ≤ (1+ε)*l2)
    (h0 : ∀ i, l0 ≤ ‖a i-rootMean a‖ ∧ ‖a i-rootMean a‖ ≤ r)
    (h1 : ∀ i, l1 ≤ ‖a i-(rootMean a+((2*r:ℝ):ℂ))‖ ∧
      ‖a i-(rootMean a+((2*r:ℝ):ℂ))‖ ≤ u1)
    (h2 : ∀ i, l2 ≤ ‖a i-(rootMean a+Complex.I*((2*r:ℝ):ℂ))‖ ∧
      ‖a i-(rootMean a+Complex.I*((2*r:ℝ):ℂ))‖ ≤ u2) : False := by
  let i0:Fin m:=⟨0,hm⟩
  have hEpsThird : ε ≤ 1/3 := by linarith
  have hu1 : u1 ≤ 4*r := NLAThreeShellDisplacement.upper_endpoint_le_four
    l1 u1 ‖a i0-(rootMean a+((2*r:ℝ):ℂ))‖ r ε hr.le hl1 (h1 i0).1
    (NLAThreeShellDisplacement.real_offset_norm (a i0) (rootMean a) r hr.le (h0 i0).2) hw1 hEpsThird
  have hu2 : u2 ≤ 4*r := NLAThreeShellDisplacement.upper_endpoint_le_four
    l2 u2 ‖a i0-(rootMean a+Complex.I*((2*r:ℝ):ℂ))‖ r ε hr.le hl2 (h2 i0).1
    (NLAThreeShellDisplacement.imaginary_offset_norm (a i0) (rootMean a) r hr.le (h0 i0).2) hw2 hEpsThird
  let Y:=centre (rootMean a) r (squaredMidpoint l0 r) (squaredMidpoint l1 u1) (squaredMidpoint l2 u2)
  have hDisk (i : Fin m) : ‖a i-Y‖ ≤ r/100 :=
    common_shell_disk (a i) (rootMean a) r ε l0 r l1 u1 l2 u2 hr hε hSmall hl0 hl1 hl2
      (h0 i) (h1 i) (h2 i) hw0 hw1 hw2 (by linarith) hu1 hu2
  have hMove:=(NLAThreeShellDisplacement.centre_displacement (a i0) (rootMean a) Y r l0 ε
    hr hl0 (h0 i0) hw0 hSmall (hDisk i0)).1
  have hMean:=mean_in_common_disk a hm Y (r/100) hDisk
  exact NLAThreeShellDisplacement.small_degree_contradiction (rootMean a) Y r hr hMove hMean

end NLARootMeanAlgebra
end
