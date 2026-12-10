module

public import SpectralRegularisation.Implementation.BrentKungSaturationWork

@[expose] public section

/-! Mathematical saturation/modular inverse contracts. The Bezout coefficient
is derived from proved coprimality. This module makes no RAM execution or
HGCD clock claim. The zero quotient ring (modulus1) is retained. -/

noncomputable section
namespace NLABrentKungModularInverse
open Polynomial NLABrentKungSaturation
variable {K : Type*} [Field K] [DecidableEq K]

theorem saturationDivisor_eq_gcd_mod (W v : K[X]) :
    saturationDivisor W v=gcd W (v^(W.natDegree+1) % W) := by
  have hLeft := saturationDivisor_dvd_left W v
  have hPower := saturationDivisor_dvd_power W v
  have hRemainder : saturationDivisor W v ∣ v^(W.natDegree+1) % W :=
    (EuclideanDomain.dvd_mod_iff hLeft).mpr hPower
  have hForward : saturationDivisor W v ∣ gcd W (v^(W.natDegree+1) % W) :=
    dvd_gcd hLeft hRemainder
  have hBackLeft := gcd_dvd_left W (v^(W.natDegree+1) % W)
  have hBackRemainder := gcd_dvd_right W (v^(W.natDegree+1) % W)
  have hBackPower := (EuclideanDomain.dvd_mod_iff hBackLeft).mp hBackRemainder
  have hBackward : gcd W (v^(W.natDegree+1) % W) ∣ saturationDivisor W v :=
    dvd_gcd hBackLeft hBackPower
  have hEq := gcd_eq_normalize hBackward hForward
  simpa only [saturationDivisor,normalize_gcd] using hEq.symm

theorem saturationDivisor_eq_gcd_modByMonic (W v : K[X]) (hW : W.Monic) :
    saturationDivisor W v=gcd W (v^(W.natDegree+1) %ₘ W) := by
  rw [modByMonic_eq_mod _ hW]
  exact saturationDivisor_eq_gcd_mod W v

theorem saturatedModulus_eq_remainder_quotient (W v : K[X]) :
    saturatedModulus W v=W / gcd W (v^(W.natDegree+1) % W) := by
  rw [saturatedModulus,saturationDivisor_eq_gcd_mod]

def bezoutInverse (M v : K[X]) (h : IsCoprime M v) : K[X] :=
  (Classical.choose (Classical.choose_spec h)) % M

theorem bezoutInverse_relation (M v : K[X]) (h : IsCoprime M v) :
    M ∣ v*bezoutInverse M v h-1 := by
  let a : K[X] := Classical.choose h
  let b : K[X] := Classical.choose (Classical.choose_spec h)
  have hBezout : a*M+b*v=1 := Classical.choose_spec (Classical.choose_spec h)
  change M ∣ v*(b%M)-1
  refine ⟨-a-v*(b/M),?_⟩
  rw [EuclideanDomain.mod_eq_sub_mul_div]
  calc
    v*(b-M*(b/M))-1=v*(b-M*(b/M))-(a*M+b*v) := by rw [hBezout]
    _=M*(-a-v*(b/M)) := by ring

theorem bezoutInverse_degree (M v : K[X]) (hM : M ≠ 0) (h : IsCoprime M v) :
    (bezoutInverse M v h).degree < M.degree :=
  degree_mod_lt _ hM

theorem bezoutInverse_eval (M v : K[X]) (h : IsCoprime M v) (z : K) (hz : M.IsRoot z) :
    v.eval z*(bezoutInverse M v h).eval z=1 := by
  obtain ⟨q,hq⟩ := bezoutInverse_relation M v h
  have hEval := congrArg (Polynomial.eval z) hq
  have hZero : M.eval z=0 := hz
  simp only [eval_sub,eval_mul,eval_one,hZero,zero_mul] at hEval
  exact sub_eq_zero.mp hEval

def inverseForSaturated [IsAlgClosed K] (W v : K[X]) (hW : W ≠ 0) : K[X] :=
  bezoutInverse (saturatedModulus W v) v (saturated_isCoprime W v hW)

theorem inverseForSaturated_relation [IsAlgClosed K] (W v : K[X]) (hW : W ≠ 0) :
    saturatedModulus W v ∣ v*inverseForSaturated W v hW-1 :=
  bezoutInverse_relation _ _ _

theorem inverseForSaturated_degree [IsAlgClosed K] (W v : K[X]) (hW : W ≠ 0) :
    (inverseForSaturated W v hW).degree < (saturatedModulus W v).degree :=
  bezoutInverse_degree _ _ (saturatedModulus_ne_zero W v hW) _

theorem inverseForSaturated_eval [IsAlgClosed K] (W v : K[X]) (hW : W ≠ 0) (z : K)
    (hz : (saturatedModulus W v).IsRoot z) :
    v.eval z*(inverseForSaturated W v hW).eval z=1 :=
  bezoutInverse_eval _ _ _ z hz

end NLABrentKungModularInverse
