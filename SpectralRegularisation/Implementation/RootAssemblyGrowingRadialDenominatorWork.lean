module

public import SpectralRegularisation.Implementation.RootIndividualRoundAmplitudeWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialInitializerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator

theorem radial_denominator_bound (p:Parameters) {A:ℕ} (cap:(A:ℝ)≤132*(p.n:ℝ)^2*p.L):
    65536*(p.n:ℝ)*(2*(p.n:ℝ)+64*A)≤(2:ℝ)^(60*p.L):=by
  let b:ℝ:=(2:ℝ)^p.L
  have n1:(1:ℝ)≤p.n:=by exact_mod_cast (show 1≤p.n by have:=p.order;omega)
  have l1:(1:ℝ)≤p.L:=by exact_mod_cast p.level_positive
  have nb:(p.n:ℝ)≤b:=by
    apply le_trans _ p.level_cover
    apply (le_div_iff₀ p.delta_positive).mpr
    have h:=mul_le_mul_of_nonneg_left (show p.delta≤64 by linarith only [p.delta_half]) (by positivity:(0:ℝ)≤p.n)
    simpa only [mul_comm] using h
  have lb:(p.L:ℝ)≤b:=by dsimp only [b];exact_mod_cast (Nat.lt_two_pow_self (n:=p.L)).le
  have b1:1≤b:=n1.trans nb
  have nBig:(p.n:ℝ)≤(p.n:ℝ)^2*p.L:=by
    calc (p.n:ℝ) ≤ (p.n:ℝ)^2 := by nlinarith only [n1,sq_nonneg ((p.n:ℝ)-1)]
         _ ≤ _ :=le_mul_of_one_le_right (by positivity) l1
  have ib:(p.n:ℝ)^2*p.L≤b^3:=by
    calc _≤b^2*b:=mul_le_mul (pow_le_pow_left₀ (by positivity) nb 2) lb (by positivity) (by positivity)
         _=b^3:=by ring
  have m:2*(p.n:ℝ)+64*A≤8450*b^3:=by linarith only [cap,nBig,ib]
  have d:65536*(p.n:ℝ)*(2*(p.n:ℝ)+64*A)≤65536*b*(8450*b^3):=
    mul_le_mul (mul_le_mul_of_nonneg_left nb (by norm_num)) m (by positivity) (by dsimp [b];positivity)
  have z:(2:ℝ)^30≤(2:ℝ)^(30*p.L):=pow_le_pow_right₀ (by norm_num) (by have := p.level_positive;omega)
  have big:30*p.L+4*p.L≤60*p.L:=by omega
  apply d.trans
  calc
    65536*b*(8450*b^3)≤(2:ℝ)^30*b^4:=by nlinarith only [pow_nonneg (by dsimp [b];positivity:b≥0) 4]
    _ ≤(2:ℝ)^(30*p.L)*b^4:=mul_le_mul_of_nonneg_right z (by positivity)
    _ =(2:ℝ)^(30*p.L+4*p.L):=by dsimp only [b];rw [pow_add,Nat.mul_comm 4 p.L,←pow_mul]
    _ ≤ _:=pow_le_pow_right₀ (by norm_num) big

theorem chosen_radial_denominator (p:Parameters) (E F: CMatrix p.n) (c:ℂ) (Ab:ℕ)
    (e:frob E≤p.delta) (f:frob F≤1) (close:‖c-coefficient p E F‖≤1/100)
    (bill:(Ab:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget c):
    65536*(p.n:ℝ)*(2*(p.n:ℝ)+64*Ab)≤(2:ℝ)^(60*p.L):=by
  have tr:‖Matrix.trace (Eᴴ*F)‖≤p.delta:=by
    simpa only [mul_one] using (trace_le_frobenius_product E F).trans (mul_le_mul e f (Real.sqrt_nonneg _) p.delta_positive.le)
  have s:0≤2*nu p*p.radius:=by have :=(nu_positive p).le;have :=p.radius_positive.le;positivity
  have cc:‖coefficient p E F‖≤32*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)):=by
    rw [coefficient,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg s]
    exact (mul_le_mul_of_nonneg_left tr s).trans (phase_multiplier_sharp p)
  have ap:‖c‖≤‖c-coefficient p E F‖+‖coefficient p E F‖:=by simpa using norm_add_le (c-coefficient p E F) (coefficient p E F)
  have m:(paperM p.n p.depth:ℝ)≤p.n:=by exact_mod_cast (paperM_bounds p).2
  have n1:(1:ℝ)≤p.n:=by exact_mod_cast (show 1≤p.n by have:=p.order;omega)
  have l1:(1:ℝ)≤p.L:=by exact_mod_cast p.level_positive
  have nl:(1:ℝ)≤(p.n:ℝ)*p.L:=one_le_mul_of_one_le_of_one_le n1 l1
  have sqrt:Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ))≤(p.n:ℝ)*p.L:=by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    have v:=mul_le_mul_of_nonneg_right m (by positivity:(0:ℝ)≤p.L)
    nlinarith only [v,nl,sq_nonneg ((p.n:ℝ)*p.L-1)]
  have cap:=mul_le_mul_of_nonneg_left sqrt (by positivity:(0:ℝ)≤32*(p.n:ℝ))
  unfold NLADyadicWeightBudget.coordinateBudget at bill
  apply radial_denominator_bound
  have ns:(1:ℝ)≤(p.n:ℝ)^2*p.L:=by simpa only [pow_two,mul_assoc] using one_le_mul_of_one_le_of_one_le n1 nl
  nlinarith only [bill,cc,ap,close,Complex.abs_re_le_norm c,Complex.abs_im_le_norm c,cap,ns]
end NLARootBatch.ReferenceStarter
end
