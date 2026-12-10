module

public import SpectralRegularisation.Implementation.RootBatchReferenceTrueLowCoordinatesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open Matrix NLALocalIterationMixedMomentContraction NLALocalIterationLowNumeratorFactorization
  NLARootBatch.MomentConstruction
open scoped BigOperators
theorem component_square_le {n:ℕ}(v:Fin n→ℂ)(i:Fin n):‖v i‖^2≤vectorSquare v:=by
  rw [Complex.sq_norm]
  exact Finset.single_le_sum (fun a _=>Complex.normSq_nonneg (v a)) (Finset.mem_univ i)
theorem observed_factor_entries {k r:ℕ}(U:Matrix (Fin k) (Fin r) ℂ)(columns:∀a,columnSquare U a≤1):
    ∀i a,‖U i a‖≤2:=by
  intro i a
  have h:‖U i a‖^2≤1:=(component_square_le (fun i=>U i a) i).trans (columns a)
  nlinarith only [h,norm_nonneg (U i a)]
theorem observed_factor_energy {n k r:ℕ}(kn:k≤n)(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(c:Fin r→ℂ)(z:ℂ)(τ:ℕ)(P:ℝ)(pos:0≤P)
    (apart:∀i,z≠x i)(rad:∀i,‖x i‖≤2)(zr:‖z‖≤2)
    (low:∀i,‖lowCoordinate x U c z i‖≤(2:ℝ)^τ*P)
    (stored:vectorSquare c≤4*vectorSquare (fun i=>∑b:Fin r,U i b*c b)):
    ∀a,‖c a‖≤8*Real.sqrt n*(2:ℝ)^τ*P:=by
  let B:ℝ:=(2:ℝ)^τ*P
  have B0:0≤B:=mul_nonneg (by positivity) pos
  have entry(i:Fin k):Complex.normSq (∑b:Fin r,U i b*c b)≤(4*B)^2:=by
    have prod:∑b:Fin r,U i b*c b=lowCoordinate x U c z i*(z-x i):=by
      unfold lowCoordinate
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (apart i))];rfl
    have h:‖∑b:Fin r,U i b*c b‖≤4*B:=by
      rw [prod,norm_mul,mul_comm (4:ℝ)]
      exact mul_le_mul (low i) ((norm_sub_le _ _).trans (by linarith only [rad i,zr])) (norm_nonneg _) B0
    rw [←Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have sum:vectorSquare (fun i=>∑b:Fin r,U i b*c b)≤(n:ℝ)*(4*B)^2:=by
    unfold vectorSquare
    calc
      _ ≤ ∑_i:Fin k,(4*B)^2:=Finset.sum_le_sum (fun i _=>entry i)
      _ ≤ _:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast kn) (sq_nonneg _)
  intro a
  have h:‖c a‖^2≤4*((n:ℝ)*(4*B)^2):=(component_square_le c a).trans (stored.trans (by gcongr))
  have s:=Real.sq_sqrt (Nat.cast_nonneg n)
  have eq:(8*Real.sqrt n*B)^2=4*((n:ℝ)*(4*B)^2):=by rw [mul_pow,mul_pow,s];ring
  have e:= (sq_le_sq₀ (norm_nonneg (c a)) (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) B0)).mp (h.trans_eq eq.symm)
  simpa only [B,mul_assoc] using e
end NLARootBatch.MomentGeometry
end
