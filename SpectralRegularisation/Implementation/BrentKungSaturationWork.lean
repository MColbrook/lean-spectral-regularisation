module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic

@[expose] public section

/-! General repeated-root saturation used before Brent--Kung trace projection.
No separability assumption is made on the input polynomial. These are pure
polynomial identities; an executed Bezout/HGCD construction is separate. -/

noncomputable section
namespace NLABrentKungSaturation
open Polynomial
variable {K : Type*} [Field K] [DecidableEq K]

def saturationDivisor (W v : K[X]) : K[X] := gcd W (v^(W.natDegree+1))
def saturatedModulus (W v : K[X]) : K[X] := W / saturationDivisor W v

theorem saturationDivisor_dvd_left (W v : K[X]) : saturationDivisor W v ∣ W :=
  gcd_dvd_left _ _

theorem saturationDivisor_dvd_power (W v : K[X]) :
    saturationDivisor W v ∣ v^(W.natDegree+1) := gcd_dvd_right _ _

theorem saturationDivisor_ne_zero (W v : K[X]) (hW : W ≠ 0) :
    saturationDivisor W v ≠ 0 := by
  intro h
  have hD := saturationDivisor_dvd_left W v
  rw [h,zero_dvd_iff] at hD
  exact hW hD

theorem divisor_mul_modulus (W v : K[X]) (hW : W ≠ 0) :
    saturationDivisor W v * saturatedModulus W v=W :=
  EuclideanDomain.mul_div_cancel' (saturationDivisor_ne_zero W v hW)
    (saturationDivisor_dvd_left W v)

theorem saturatedModulus_ne_zero (W v : K[X]) (hW : W ≠ 0) :
    saturatedModulus W v ≠ 0 := by
  intro h
  have hMul := divisor_mul_modulus W v hW
  rw [h,mul_zero] at hMul
  exact hW hMul.symm

theorem saturationDivisor_monic (W v : K[X]) (hW : W ≠ 0) :
    (saturationDivisor W v).Monic := by
  simpa only [saturationDivisor,normalize_gcd] using
    monic_normalize (saturationDivisor_ne_zero W v hW)

theorem saturatedModulus_monic (W v : K[X]) (hW : W.Monic) :
    (saturatedModulus W v).Monic := by
  apply (saturationDivisor_monic W v hW.ne_zero).of_mul_monic_left
  rw [divisor_mul_modulus W v hW.ne_zero]
  exact hW

theorem multiplicity_le_degree (W : K[X]) (hW : W ≠ 0) (z : K) :
    W.rootMultiplicity z ≤ W.natDegree := by
  have h := natDegree_le_of_dvd (pow_rootMultiplicity_dvd W z) hW
  simpa only [natDegree_pow,natDegree_X_sub_C,Nat.mul_one] using h

theorem saturated_multiplicity (W v : K[X]) (hW : W ≠ 0) (z : K) :
    (saturatedModulus W v).rootMultiplicity z=
      if v.IsRoot z then 0 else W.rootMultiplicity z := by
  have hD := saturationDivisor_ne_zero W v hW
  have hMass := rootMultiplicity_mul
    (show saturationDivisor W v*saturatedModulus W v ≠ 0 by
      rw [divisor_mul_modulus W v hW];exact hW) (x:=z)
  rw [divisor_mul_modulus W v hW] at hMass
  by_cases hz : v.IsRoot z
  · rw [if_pos hz]
    have hLinear : X-C z ∣ v := dvd_iff_isRoot.mpr hz
    have hPow : (X-C z)^W.rootMultiplicity z ∣ v^(W.natDegree+1) :=
      (pow_dvd_pow (X-C z) ((multiplicity_le_degree W hW z).trans (Nat.le_succ _))).trans
        (pow_dvd_pow_of_dvd hLinear _)
    have hGcd : (X-C z)^W.rootMultiplicity z ∣ saturationDivisor W v :=
      dvd_gcd (pow_rootMultiplicity_dvd W z) hPow
    have hLower := (le_rootMultiplicity_iff hD).mpr hGcd
    omega
  · rw [if_neg hz]
    have hEval : v.eval z ≠ 0 := hz
    have hDNotRoot : ¬(saturationDivisor W v).IsRoot z := by
      intro hRoot
      obtain ⟨q,hq⟩ := saturationDivisor_dvd_power W v
      have hEvalPow := congrArg (Polynomial.eval z) hq
      have hNotZero : (v^(W.natDegree+1)).eval z ≠ 0 := by
        simpa only [eval_pow] using pow_ne_zero (W.natDegree+1) hEval
      have hZero : (saturationDivisor W v).eval z=0 := hRoot
      exact hNotZero (by simpa only [eval_mul,hZero,zero_mul] using hEvalPow)
    rw [rootMultiplicity_eq_zero hDNotRoot,zero_add] at hMass
    exact hMass.symm

theorem saturated_eval_ne_zero_of_root (W v : K[X]) (hW : W ≠ 0) (z : K)
    (hz : v.IsRoot z) : (saturatedModulus W v).eval z ≠ 0 := by
  have hMultiplicity : (saturatedModulus W v).rootMultiplicity z=0 := by
    rw [saturated_multiplicity W v hW z,if_pos hz]
  intro hRoot
  have hPositive := (rootMultiplicity_pos (saturatedModulus_ne_zero W v hW)).mpr hRoot
  omega

theorem saturated_isCoprime [IsAlgClosed K] (W v : K[X]) (hW : W ≠ 0) :
    IsCoprime (saturatedModulus W v) v := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
  intro z
  by_cases hz : v.IsRoot z
  · exact Or.inl (by simpa using saturated_eval_ne_zero_of_root W v hW z hz)
  · exact Or.inr (by simpa using hz)

theorem saturationDivisor_isRoot_iff (W v : K[X]) (z : K) :
    (saturationDivisor W v).IsRoot z ↔ W.IsRoot z ∧ v.IsRoot z := by
  constructor
  · intro hz
    have hZero : (saturationDivisor W v).eval z=0 := hz
    have hWRoot : W.IsRoot z := by
      obtain ⟨q,hq⟩ := saturationDivisor_dvd_left W v
      change W.eval z=0
      rw [hq,eval_mul,hZero,zero_mul]
    have hPowerRoot : (v^(W.natDegree+1)).eval z=0 := by
      obtain ⟨q,hq⟩ := saturationDivisor_dvd_power W v
      rw [hq,eval_mul,hZero,zero_mul]
    refine ⟨hWRoot,?_⟩
    change v.eval z=0
    by_contra h
    exact (pow_ne_zero (W.natDegree+1) h) (by simpa only [eval_pow] using hPowerRoot)
  · rintro ⟨hW,hv⟩
    apply dvd_iff_isRoot.mp
    apply dvd_gcd (dvd_iff_isRoot.mpr hW)
    apply dvd_iff_isRoot.mpr
    change (v^(W.natDegree+1)).eval z=0
    have hZero : v.eval z=0 := hv
    simp only [eval_pow,hZero,zero_pow (Nat.succ_ne_zero _)]

/-- Removed factors meet no member of the parameter pencil when W,f,v have
no common zero. No simple-root or separability assumption is introduced. -/
theorem removedFactor_pencil_isCoprime [IsAlgClosed K] (W f v : K[X])
    (hNoCommon : ∀ z, W.IsRoot z → v.IsRoot z → f.eval z ≠ 0) (t : K) :
    IsCoprime (saturationDivisor W v) (f-C t*v) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
  intro z
  by_cases hz : (saturationDivisor W v).IsRoot z
  · have hRoots := (saturationDivisor_isRoot_iff W v z).mp hz
    have hF := hNoCommon z hRoots.1 hRoots.2
    have hV : v.eval z=0 := hRoots.2
    right
    simpa [hV] using hF
  · exact Or.inl (by simpa using hz)

end NLABrentKungSaturation
