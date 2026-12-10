module

public import SpectralRegularisation.Implementation.RootBatchSelectedRowOuterClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace NLARootBatch.MixedReference
open NLARootLocalStagePotential NLARootPhaseParameters

def phaseScale (p : Parameters) : ℝ :=
  ((p.n:ℝ)^(1+545/576:ℝ)+(p.n:ℝ)*(paperM p.n p.depth:ℝ))*(p.L:ℝ)^11
def finalScale (p : Parameters) : ℝ := (p.n:ℝ)^3*(p.L:ℝ)^12
def roundedPhase (p : Parameters) (C : ℝ) : ℕ := ⌈C*phaseScale p⌉₊+10
def roundedFinal (p : Parameters) (C D : ℝ) : ℕ := ⌈D*finalScale p⌉₊+roundedPhase p C+10

theorem phase_scale_positive (p : Parameters) : 1≤phaseScale p := by
  have n:(1:ℝ)≤p.n:=by exact_mod_cast (show 1≤p.n by have:=p.order;omega)
  have a:(1:ℝ)≤(p.n:ℝ)^(1+545/576:ℝ):=Real.one_le_rpow n (by norm_num)
  have b:(0:ℝ)≤(p.n:ℝ)*(paperM p.n p.depth:ℝ):=by positivity
  have l:(1:ℝ)≤(p.L:ℝ)^11:=one_le_pow₀ (by exact_mod_cast p.level_positive)
  exact one_le_mul_of_one_le_of_one_le (by linarith) l

theorem phase_scale_le_final_scale (p : Parameters) : phaseScale p≤finalScale p := by
  have n:(2:ℝ)≤p.n:=by exact_mod_cast p.order
  have l:(1:ℝ)≤p.L:=by exact_mod_cast p.level_positive
  have rank:paperM p.n p.depth≤p.n:=by
    simpa only [paperM] using (phaseM_bounds p.n (if p.n<2^20 then 2 else p.depth) p.order).2
  have rankReal:(paperM p.n p.depth:ℝ)≤p.n:=by exact_mod_cast rank
  have power:(p.n:ℝ)^(1+545/576:ℝ)≤(p.n:ℝ)^2:=by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ)≤p.n)
      (show (1+545/576:ℝ)≤2 by norm_num)
  have nm:(p.n:ℝ)*(paperM p.n p.depth:ℝ)≤(p.n:ℝ)^2:=by
    have h:=mul_le_mul_of_nonneg_left rankReal (Nat.cast_nonneg p.n : (0:ℝ)≤p.n)
    nlinarith only [h]
  have log:(p.L:ℝ)^11≤(p.L:ℝ)^12:=pow_le_pow_right₀ l (by decide)
  unfold phaseScale finalScale
  calc
    _≤(2*(p.n:ℝ)^2)*(p.L:ℝ)^11:=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _≤((p.n:ℝ)*(p.n:ℝ)^2)*(p.L:ℝ)^12:=mul_le_mul
      (mul_le_mul_of_nonneg_right n (sq_nonneg _)) log (by positivity) (by positivity)
    _=_:=by ring

theorem rounded_phase_clock (p : Parameters) (C : ℝ) (nonnegative : 0≤C) :
    (roundedPhase p C:ℝ)≤(C+11)*phaseScale p := by
  have one:=phase_scale_positive p
  have cs:0≤C*phaseScale p:=mul_nonneg nonnegative (by linarith)
  have ceil:=Nat.ceil_lt_add_one cs
  unfold roundedPhase
  push_cast
  nlinarith only [ceil,one]

theorem rounded_final_clock (p : Parameters) (C D : ℝ) (c0 : 0≤C) (d0 : 0≤D) :
    (roundedFinal p C D:ℝ)≤(D+C+22)*finalScale p := by
  have one:1≤finalScale p:=(phase_scale_positive p).trans (phase_scale_le_final_scale p)
  have ceil:=Nat.ceil_lt_add_one (mul_nonneg d0 (by linarith : 0≤finalScale p))
  have phase: (roundedPhase p C:ℝ)≤(C+11)*finalScale p:=
    (rounded_phase_clock p C c0).trans
      (mul_le_mul_of_nonneg_left (phase_scale_le_final_scale p) (by linarith))
  unfold roundedFinal
  push_cast
  nlinarith only [ceil,phase,one]

theorem uniform_rounded_phase_tariff (p : Parameters) (C : ℝ) (c0 : 0≤C) :
    (5*(roundedPhase p C:ℝ))≤(5*(C+11))*phaseScale p := by
  nlinarith only [rounded_phase_clock p C c0]
theorem uniform_rounded_final_tariff (p : Parameters) (C D : ℝ) (c0 : 0≤C) (d0 : 0≤D) :
    (4*(roundedFinal p C D:ℝ))≤(4*(D+C+22))*finalScale p := by
  nlinarith only [rounded_final_clock p C D c0 d0]

theorem ceil_phase_dominates (p : Parameters) (C : ℝ) (a : ℕ) (bound : (a:ℝ)≤C*phaseScale p) :
    a≤roundedPhase p C := by
  have h:(a:ℝ)≤(⌈C*phaseScale p⌉₊:ℝ):=bound.trans (Nat.le_ceil _)
  have hn:a≤⌈C*phaseScale p⌉₊:=by exact_mod_cast h
  unfold roundedPhase;omega
theorem ceil_final_dominates (p : Parameters) (C D : ℝ) (b : ℕ) (bound : (b:ℝ)≤D*finalScale p) :
    b≤roundedFinal p C D := by
  have h:(b:ℝ)≤(⌈D*finalScale p⌉₊:ℝ):=bound.trans (Nat.le_ceil _)
  have hn:b≤⌈D*finalScale p⌉₊:=by exact_mod_cast h
  unfold roundedFinal;omega
#print axioms phase_scale_positive
#print axioms phase_scale_le_final_scale
#print axioms rounded_phase_clock
#print axioms rounded_final_clock
#print axioms uniform_rounded_phase_tariff
#print axioms uniform_rounded_final_tariff
#print axioms ceil_phase_dominates
#print axioms ceil_final_dominates
end NLARootBatch.MixedReference
end
