module

public import SpectralRegularisation.Implementation.RootAssemblyMixedScalarCubicPriceWork
public import SpectralRegularisation.Implementation.RootAssemblyActualPhaseCutoffWork
public import SpectralRegularisation.Implementation.RootGlobalExponentBudgetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 26000
namespace NLARootBatch.MixedReference
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootGlobalExponentBudget

def mixedPhaseOuterCoefficient (I P B : ℝ) : ℝ := 600*max I (2*P)+B+24001611

/-- A subcubic phase bill is divided by the actual integral gain mass;
the floor loss costs exactly the factor two retained here. -/
theorem phase_tariff_from_mass (n m L : ℕ) (n1 : 1≤n) (α ρ P phase : ℝ)
    (hP : 0≤P) (mass : (n:ℝ)^α/2≤m)
    (priced : phase≤P*(n:ℝ)^(1+ρ)*(L:ℝ)^11) :
    phase≤2*P*(n:ℝ)*(m:ℝ)*(n:ℝ)^(max (ρ-α) 0)*(L:ℝ)^11 := by
  have N:(1:ℝ)≤n:=by exact_mod_cast n1
  have pos:(0:ℝ)<n:=by linarith
  have ex:ρ≤α+max (ρ-α) 0:=by have:=le_max_left (ρ-α) 0;linarith
  have mulMass:(n:ℝ)^ρ≤2*(m:ℝ)*(n:ℝ)^(max (ρ-α) 0):=by
    calc
      _ ≤(n:ℝ)^(α+max (ρ-α) 0):=Real.rpow_le_rpow_of_exponent_le N ex
      _ =(n:ℝ)^α*(n:ℝ)^(max (ρ-α) 0):=Real.rpow_add pos _ _
      _ ≤_:=mul_le_mul_of_nonneg_right (by linarith only [mass]) (by positivity)
  calc
    _ ≤P*(n:ℝ)^(1+ρ)*(L:ℝ)^11:=priced
    _ =P*(n:ℝ)*(n:ℝ)^ρ*(L:ℝ)^11:=by rw [Real.rpow_add pos,Real.rpow_one];ring
    _ ≤P*(n:ℝ)*(2*(m:ℝ)*(n:ℝ)^(max (ρ-α) 0))*(L:ℝ)^11:=by gcongr
    _ =_:=by ring

/-- Exact scalar charge of the already verified alternating controller,
including its restart/finishing terms. It keeps the depth-one power until
the actual parent dimension reduction is applied. -/
theorem mixed_scalar_phase_power_tariff (n m L : ℕ) (n1 : 1≤n) (m1 : 1≤m) (L1 : 1≤L)
    (α ρ I P B i phase bill : ℝ) (hi : 0≤I) (hp : 0≤P) (hb : 0≤B)
    (mass : (n:ℝ)^α/2≤m) (ic : i≤I*(n:ℝ)^2*(L:ℝ)^11)
    (pc : phase≤P*(n:ℝ)^(1+ρ)*(L:ℝ)^11)
    (bc : bill≤B*(n:ℝ)^3*(L:ℝ)^12) :
    rateByGain i phase n m*(2*(n:ℝ)^2*(L:ℝ)+4)+bill+6000400*((n:ℝ)+1)^2*(L:ℝ)+11≤
      mixedPhaseOuterCoefficient I P B*(n:ℝ)^(3+max (ρ-α) 0)*(L:ℝ)^12 := by
  let D:ℝ:=(n:ℝ)^(max (ρ-α) 0)
  have N:(1:ℝ)≤n:=by exact_mod_cast n1
  have np:(0:ℝ)<n:=by linarith
  have D1:1≤D:=Real.one_le_rpow N (le_max_right _ _)
  have D0:0≤D:=by linarith
  have iScaled:i≤(I*D)*(n:ℝ)^2*(L:ℝ)^11:=by
    apply ic.trans
    gcongr
    exact le_mul_of_one_le_right hi D1
  have pScaled:phase≤((2*P)*D)*(n:ℝ)*(m:ℝ)*(L:ℝ)^11:=by
    have h:=phase_tariff_from_mass n m L n1 α ρ P phase hp mass pc
    simpa only [D,mul_assoc,mul_left_comm,mul_comm] using h
  have bScaled:bill≤(B*D)*(n:ℝ)^3*(L:ℝ)^12:=by
    apply bc.trans
    gcongr
    exact le_mul_of_one_le_right hb D1
  have base:=mixed_scalar_cubic_tariff n m L n1 m1 L1 (I*D) ((2*P)*D) (B*D) i phase bill
    (by positivity) (by positivity) (by positivity) iScaled pScaled bScaled
  have mx:max (I*D) ((2*P)*D)≤max I (2*P)*D:=
    max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) D0)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) D0)
  have coeff:600*max (I*D) ((2*P)*D)+B*D+24001611≤mixedPhaseOuterCoefficient I P B*D:=by
    unfold mixedPhaseOuterCoefficient
    nlinarith only [mx,D1]
  calc
    _ ≤(600*max (I*D) ((2*P)*D)+B*D+24001611)*(n:ℝ)^3*(L:ℝ)^12:=base
    _ ≤(mixedPhaseOuterCoefficient I P B*D)*(n:ℝ)^3*(L:ℝ)^12:=by gcongr
    _ =mixedPhaseOuterCoefficient I P B*((n:ℝ)^3*D)*(L:ℝ)^12:=by ring
    _ =_:=by rw [Real.rpow_add np];norm_num [D] <;>ring

theorem accelerated_mixed_phase_power_tariff (p : Parameters) (acc : accelerated p)
    (I P B i phase bill : ℝ) (hi : 0≤I) (hp : 0≤P) (hb : 0≤B)
    (ic : i≤I*(p.n:ℝ)^2*(p.L:ℝ)^11)
    (pc : phase≤P*(p.n:ℝ)^(1+localOverheadExponent)*(p.L:ℝ)^11)
    (bc : bill≤B*(p.n:ℝ)^3*(p.L:ℝ)^12) :
    rateByGain i phase p.n (paperM p.n p.depth)*(2*(p.n:ℝ)^2*(p.L:ℝ)+4)+bill+
      6000400*((p.n:ℝ)+1)^2*(p.L:ℝ)+11≤
      mixedPhaseOuterCoefficient I P B*(p.n:ℝ)^(3+max (localOverheadExponent-depthExponent p.depth) 0)*(p.L:ℝ)^12 := by
  exact mixed_scalar_phase_power_tariff p.n (paperM p.n p.depth) p.L (by have:=p.order;omega)
    (paperM_bounds p).1 p.level_positive (depthExponent p.depth) localOverheadExponent I P B i phase bill
    hi hp hb (phase_mass_half p acc) ic pc bc
#print axioms phase_tariff_from_mass
#print axioms mixed_scalar_phase_power_tariff
#print axioms accelerated_mixed_phase_power_tariff
end NLARootBatch.MixedReference
end
