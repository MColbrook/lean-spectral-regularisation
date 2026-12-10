module

public import SpectralRegularisation.Implementation.RootIndividualPhaseTransformCostWork
public import SpectralRegularisation.Implementation.RootIndividualPhaseTransformLengthWork
public import SpectralRegularisation.Implementation.RootRecursionPrecisionEnvelopeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open NLARootLocalStagePotential NLARootFirstIndividualPhase NLARootRecursionPrecisionEnvelope

def roundPhaseLog (p : Parameters) : ℕ :=
  30+2*Nat.clog 2 (p.n+1)+Nat.clog 2 (p.L+1)
def transformCharge (p : Parameters) : ℝ :=
  ((2:ℝ)^24)^2*((p.n:ℝ)+1)^2*((p.L:ℝ)+1)^2*(roundPhaseLog p:ℝ)^2

theorem round_transform_log (p : Parameters) {Ab u : ℕ}
    (amplitude : (Ab:ℝ)≤2+128*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)))
    (hs : u≤commonSize (p.n+Ab)) : Nat.clog 2 u+4 ≤ roundPhaseLog p := by
  have length:=round_transform_length p amplitude hs
  have hn : (1:ℝ)≤(p.n:ℝ)+1:=by linarith only [Nat.cast_nonneg p.n (α:=ℝ)]
  have poly : ((p.n:ℝ)+1)^((3:ℝ)/2)≤((p.n:ℝ)+1)^2:=by
    simpa using Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (3:ℝ)/2≤2)
  have bounded : (u:ℝ)≤(2:ℝ)^24*((p.n:ℝ)+1)^2*((p.L:ℝ)+1):=length.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left poly (by positivity)) (by positivity))
  have cap : u≤2^24*(p.n+1)^2*(p.L+1):=by exact_mod_cast bounded
  have k:=Nat.clog_mono_right 2 cap
  have t:=clog_product ((2:ℕ)^24*(p.n+1)^2) (p.L+1)
  have q:=clog_product ((2:ℕ)^24) ((p.n+1)^2)
  have c : Nat.clog 2 ((2:ℕ)^24)≤24:=Nat.clog_le_of_le_pow (by decide)
  have sq:=clog_power (p.n+1) 2
  unfold roundPhaseLog
  omega

theorem round_transform_charge (p : Parameters) {Ab u : ℕ}
    (amplitude : (Ab:ℝ)≤2+128*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)))
    (positive : 1≤u) (hs : u≤commonSize (p.n+Ab)) :
    (u:ℝ)^NLAPolynomialClientRuntime.exponent 7≤transformCharge p ∧
    ((Nat.clog 2 u:ℝ)+4)^2*(u:ℝ)^NLAPolynomialClientRuntime.exponent 7≤transformCharge p := by
  have length:=round_transform_length p amplitude hs
  have hn : (1:ℝ)≤(p.n:ℝ)+1:=by linarith only [Nat.cast_nonneg p.n (α:=ℝ)]
  have hL : (1:ℝ)≤(p.L:ℝ)+1:=by linarith only [Nat.cast_nonneg p.L (α:=ℝ)]
  have power:=round_transform_power positive (by norm_num : (1:ℝ)≤2^24) hn hL length
  have lg : (Nat.clog 2 u:ℝ)+4≤(roundPhaseLog p:ℝ):=by exact_mod_cast round_transform_log p amplitude hs
  have p2:=pow_le_pow_left₀ (by positivity : 0≤(Nat.clog 2 u:ℝ)+4) lg 2
  have both:=mul_le_mul p2 power (Real.rpow_nonneg (by positivity : 0≤(u:ℝ)) _) (sq_nonneg _)
  have lo : (1:ℝ)≤((Nat.clog 2 u:ℝ)+4)^2:=by nlinarith only [Nat.cast_nonneg (Nat.clog 2 u) (α:=ℝ),sq_nonneg (Nat.clog 2 u:ℝ)]
  have q : ((Nat.clog 2 u:ℝ)+4)^2*(u:ℝ)^NLAPolynomialClientRuntime.exponent 7≤transformCharge p:=by
    simpa only [transformCharge,mul_comm ((roundPhaseLog p:ℝ)^2)] using both
  refine ⟨?_,q⟩
  apply le_trans _ q
  simpa only [one_mul] using (mul_le_mul_of_nonneg_right lo
    (Real.rpow_nonneg (by positivity : 0≤(u:ℝ)) (NLAPolynomialClientRuntime.exponent 7)))

end NLARootIndividualReference
end
