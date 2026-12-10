module

public import SpectralRegularisation.Implementation.RootRepeatedTrialBootstrapWork
public import SpectralRegularisation.Implementation.RootRepeatedIndividualSpectrumWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator BigOperators

theorem corrected_budget_after_two {p : Parameters} {A : CMatrix p.n} {dir sel b r f last : MachineState}
    {z y : ℂ} {δ : ℝ} {seed : Program} {dt : ℕ}
    (origin : NLARootFirstIndividualCall.Result p.n A δ seed p sel dir dt)
    (h : SelectedAgain p A dir z b r f) (normA : ‖A‖≤1) (F : CMatrix p.n) :
    let x : Point p.n:=⟨physicalB p.n b,physicalE p.n b⟩
    let trial:=phasePoint p x F F y
    let installed : Point p.n:=⟨physicalB p.n last,physicalE p.n last⟩
    ‖trial.B-A‖<p.delta/3 → Materialized p trial.B trial.E last → potential p x≤potential p installed →
      frob installed.E<p.delta/(2:ℝ)^10 ∧ ‖installed.B-A‖<p.delta/3 ∧ ‖installed.B‖<2 ∧
        G0 p<‖installed.B.charpoly.discr‖ ∧ installed.B.charpoly.Separable :=by
  intro x trial installed nearby m gain
  obtain ⟨dist,seed,proxy,floor⟩:=retained_seed_budget origin h
  let B0:=NLARootFirstIndividualPencil.B p.n dir
  have move : frob (installed.B-trial.B)≤eta p:=m.small
  have E : installed.E=trial.E:=m.error
  have errEq : installed.B-B0-installed.E=(x.B-B0-x.E)+(installed.B-trial.B):=by
    rw [E]
    change _-(x.E+_) =_+(_-(x.B+_))
    abel
  have ecap : proxyError B0 installed≤2*eta p:=by
    change frob (installed.B-B0-installed.E)≤_
    rw [errEq]
    exact (frob_add_le _ _).trans (by change frob (x.B-B0-x.E)≤eta p at proxy;linarith only [proxy,move])
  have t2 : 2≤(T p:ℝ):=by
    have low : 2≤T p:=by
      unfold T
      have pn:=p.order
      have pl:=p.level_positive
      have n1 : 1≤p.n^2:=Nat.one_le_pow _ _ (by omega)
      have t:=Nat.mul_le_mul (Nat.mul_le_mul_left (2^16) n1) pl
      exact (by norm_num : 2≤(2:ℕ)^16*1*1).trans t
    exact_mod_cast low
  have small : eta p≤p.delta:=by
    have hn : (1:ℝ)≤p.n:=by exact_mod_cast (by have:=p.order;omega : 1≤p.n)
    have hL : (1:ℝ)≤p.L:=by exact_mod_cast p.level_positive
    have hn2 : (1:ℝ)≤(p.n:ℝ)^2:=by nlinarith only [hn]
    have big : (1:ℝ)≤(2:ℝ)^30*(p.n:ℝ)^2:=by nlinarith only [hn2]
    have den:=big.trans (le_mul_of_one_le_right (by positivity) hL)
    unfold eta
    exact div_le_self p.delta_positive.le den
  have mt:=(operator_le_frob (installed.B-trial.B)).trans move
  have nb : ‖installed.B‖≤2:=by
    have eq: installed.B=(installed.B-trial.B)+((trial.B-A)+A):=by abel
    calc
      _=‖(installed.B-trial.B)+((trial.B-A)+A)‖:=congrArg norm eq
      _≤‖installed.B-trial.B‖+(‖trial.B-A‖+‖A‖):=(norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _≤2:=by linarith only [mt,small,nearby,normA,p.delta_half]
  have nz:=NLABrentKungPencilAlgebra.monic_separable_discr_ne_zero _ installed.B.charpoly_monic m.simple
  exact bootstrap_from_derived_floor p A B0 installed normA dist seed nz nb
    (ecap.trans (mul_le_mul_of_nonneg_right t2 (eta_positive p).le)) (by linarith only [gain,floor])
end NLARootIndividualReference
end
