module

public import SpectralRegularisation.Implementation.RootBatchMeasuredNominalMotionWork
public import SpectralRegularisation.Implementation.RootAssemblyGrowingRadialDenominatorWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference NLARootTerminalContinuation
  NLARootBatch.Log NLARootBatch.Gather
open scoped Matrix.Norms.L2Operator

theorem signed_frobenius_three_quarters (p:Parameters)(X:CMatrix p.n)(a:MachineState)
    (lu:‖nominalLeft (inputTerm p.n a)-termLeft X (inputTerm p.n a)‖≤signEps p.n p.L)
    (un:‖termLeft X (inputTerm p.n a)‖≤1)(vn:‖nominalRight (inputTerm p.n a)‖≤1/2):
    frob (nominalDirection p.n a)≤3/4:=by
  let U:=nominalLeft (inputTerm p.n a)
  let V:=nominalRight (inputTerm p.n a)
  let A:=termLeft X (inputTerm p.n a)
  have diff:‖U‖-‖A‖≤‖U-A‖:=norm_sub_norm_le _ _
  have eps:signEps p.n p.L≤1/2:=(signEps_scale p.n p.L (by have:=p.order;omega)).2
  have Ucap:‖U‖≤3/2:=by change ‖U-A‖≤_ at lu;change ‖A‖≤1 at un;linarith only [lu,diff,un,eps]
  change frob (outerProduct (fun i=>U i) (fun i=>V i))≤_
  rw [frob_outer]
  exact (mul_le_mul Ucap vn (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem actual_signed_amplitude (p:Parameters)(E F:CMatrix p.n)(c:ℂ)(Ab:ℕ)
    (e:frob E≤p.delta)(f:frob F≤3/4)(close:‖c-coefficient p E F‖≤1/100)
    (bill:(Ab:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget c):
    (Ab:ℝ)≤2+128*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)):=by
  let amp:ℝ:=(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ))
  have n1:(1:ℝ)≤p.n:=by exact_mod_cast (show 1≤p.n by have:=p.order;omega)
  have m1:(1:ℝ)≤paperM p.n p.depth:=by exact_mod_cast (paperM_bounds p).1
  have l1:(1:ℝ)≤p.L:=by exact_mod_cast p.level_positive
  have ml:(1:ℝ)≤(paperM p.n p.depth:ℝ)*(p.L:ℝ):=one_le_mul_of_one_le_of_one_le m1 l1
  have sr:(1:ℝ)≤Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)):=by simpa using Real.sqrt_le_sqrt ml
  have pos:1≤amp:=one_le_mul_of_one_le_of_one_le n1 sr
  have tr:‖Matrix.trace (Eᴴ*F)‖≤p.delta*(3/4):=(trace_le_frobenius_product E F).trans (mul_le_mul e f (Real.sqrt_nonneg _) p.delta_positive.le)
  have sn:0≤2*nu p*p.radius:=by have :=(nu_positive p).le;have :=p.radius_positive.le;positivity
  have mult:=phase_multiplier_sharp p
  have cap:‖coefficient p E F‖≤24*amp:=by
    rw [coefficient,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg sn]
    apply (mul_le_mul_of_nonneg_left tr sn).trans
    dsimp only [amp];nlinarith only [mult]
  have ap:‖c‖≤‖c-coefficient p E F‖+‖coefficient p E F‖:=by simpa using norm_add_le (c-coefficient p E F) (coefficient p E F)
  unfold NLADyadicWeightBudget.coordinateBudget at bill
  change (Ab:ℝ)≤2+128*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ))
  dsimp only [amp] at cap pos
  linarith only [bill,cap,pos,close,ap,Complex.abs_re_le_norm c,Complex.abs_im_le_norm c]
end NLARootBatch.LocalTarget
end
