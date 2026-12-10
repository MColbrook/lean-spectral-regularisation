module

public import SpectralRegularisation.Implementation.RootReselectInstalledWork
public import SpectralRegularisation.Implementation.RootFirstInstalledBootstrapWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator BigOperators

theorem retained_seed_budget {p : Parameters} {A : CMatrix p.n} {dir sel b r f : MachineState}
    {z : ℂ} {δ : ℝ} {seed : Program} {dt : ℕ}
    (origin : NLARootFirstIndividualCall.Result p.n A δ seed p sel dir dt)
    (h : SelectedAgain p A dir z b r f) :
    let B0:=NLARootFirstIndividualPencil.B p.n dir
    let x : Point p.n:=⟨physicalB p.n b,physicalE p.n b⟩
    ‖B0-A‖<p.delta/4 ∧ (p.delta/(8*(p.n:ℝ)))^(d p)≤‖B0.charpoly.discr‖ ∧
      proxyError B0 x≤eta p ∧ Real.log ‖B0.charpoly.discr‖≤potential p x :=by
  intro B0 x
  have en:=origin.first_selection.parameter_delta
  have gap:=origin.reference.node_gap
  rw [←en] at gap
  have seed:=NLARootOldPoleSeedDiscriminant.charpoly_discr_lower (by have:=p.order;omega : 1≤p.n)
    B0 _ _ _ origin.reference.inverse.2 origin.reference.diagonalization
    (p.delta/(8*(p.n:ℝ))) (by have:=p.delta_positive;positivity) gap
  obtain ⟨m,_,_,_,gain⟩:=h.installed
  let F:=((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir
  have err : physicalE p.n b=F:=m.error
  have proxy : proxyError B0 x≤eta p:=by
    change frob (physicalB p.n b-B0-physicalE p.n b)≤eta p
    rw [err,show physicalB p.n b-B0-F=physicalB p.n b-(B0+F) by abel]
    exact m.small
  have start : potential p ⟨B0,0⟩=Real.log ‖B0.charpoly.discr‖:=by simp [potential,frobeniusSquared]
  have weights : 0≤(∑ i : Fin p.n,(NLAIndividualReferenceSelector.weight dir i:ℝ))/100:=by positivity
  change potential p ⟨B0,0⟩+_≤potential p x at gain
  rw [start] at gain
  exact ⟨en ▸ origin.reference.error,seed,proxy,by linarith only [gain,weights]⟩

theorem trial_budget {p : Parameters} {A : CMatrix p.n} {dir sel b r f : MachineState}
    {z : ℂ} {δ : ℝ} {seed : Program} {dt : ℕ}
    (origin : NLARootFirstIndividualCall.Result p.n A δ seed p sel dir dt)
    (h : SelectedAgain p A dir z b r f) (normA : ‖A‖≤1) (F : CMatrix p.n) (y : ℂ) :
    let x : Point p.n:=⟨physicalB p.n b,physicalE p.n b⟩
    let trial:=phasePoint p x F F y
    trial.B.charpoly.discr≠0 → ‖trial.B‖≤2 → potential p x≤potential p trial →
      frob trial.E<p.delta/(2:ℝ)^10 ∧ ‖trial.B-A‖<p.delta/3 ∧ ‖trial.B‖<2 ∧
      G0 p<‖trial.B.charpoly.discr‖ ∧ trial.B.charpoly.Separable :=by
  intro x trial nz cap gain
  obtain ⟨dist,seed,proxy,floor⟩:=retained_seed_budget origin h
  let B0:=NLARootFirstIndividualPencil.B p.n dir
  have same : proxyError B0 trial=proxyError B0 x:=by
    unfold proxyError
    change frob (x.B+((p.radius:ℂ)*y) • F-B0-(x.E+((p.radius:ℂ)*y) • F))=frob (x.B-B0-x.E)
    congr 1;abel
  have coeff : 1≤(T p:ℝ):=by
    have H : 0<T p:=by unfold T;have:=p.order;have:=p.level_positive;positivity
    exact_mod_cast H
  have budget:=mul_le_mul_of_nonneg_right coeff (eta_positive p).le
  apply bootstrap_from_derived_floor p A B0 trial normA dist seed nz cap
  · rw [same];exact proxy.trans (by simpa using budget)
  · linarith only [floor,gain]
end NLARootIndividualReference
end
