module

public import SpectralRegularisation.Implementation.RootBatchAcceptedHistoryCorrectionBudgetWork
public import SpectralRegularisation.Implementation.RootAssemblyBatchReferenceGainsWork
public import SpectralRegularisation.Implementation.RootBatchChosenPhaseSimpleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation NLARootIndividualReference NLARootBatch.PricedIteration
open scoped Matrix.Norms.L2Operator
theorem accepted_before_next_query {p:Parameters}{A base:CMatrix p.n}{j k:ℕ}{s:MachineState}
    (cp:IndividualCheckpoint p A base j s)(acc:accelerated p)(used:k≤paperK p.n)(start current:Point p.n)
    (same:start.E=physicalE p.n s)(first:frob (start.B-physicalB p.n s)≤eta p)
    (inside:frob ((current.B-start.B)-(current.E-start.E))≤(k:ℝ)*eta p)
    (motion:‖current.B-start.B‖≤2*(k:ℝ)*p.radius)(nz:current.B.charpoly.discr≠0)
    (initialDisc:(1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n s).charpoly.discr‖≤‖start.B.charpoly.discr‖)
    (gained:potential p start+(k:ℝ)*(paperM p.n p.depth:ℝ)/25≤potential p current):
    ‖current.B‖≤3/2 ∧ G0 p≤‖current.B.charpoly.discr‖ ∧ frob current.E≤p.delta ∧
      ‖current.B-A‖+eta p<p.delta/3 ∧ k+1≤p.n ∧ k≤T p:=by
  let prior:Point p.n:=⟨physicalB p.n s,physicalE p.n s⟩
  have led:TerminalLedger p base j prior:=cp.stored.ledger
  obtain ⟨norm,rank,count⟩:=accepted_head_window cp acc used start.B current.B first motion
  have paid:=batch_change_count cp.stored.seed led used
  have proxy:=full_batch_proxy_bound p led (q:=k) (start:=start) (pending:=current) (next:=current) same rfl first inside
    (by simpa only [sub_self,frob_zero] using (eta_positive p).le)
  have Tbound:((j+k+2:ℕ):ℝ)≤(T p:ℝ):=by exact_mod_cast paid.le
  have nz0:=NLABrentKungPencilAlgebra.monic_separable_discr_ne_zero _ prior.B.charpoly_monic led.simple
  have order:(1:ℝ)≤p.n:=by exact_mod_cast (show 1≤p.n by have:=p.order;omega)
  have cube:(1:ℝ)≤(p.n:ℝ)^3:=one_le_pow₀ order
  have frac:1/(500*(p.n:ℝ)^3)≤1/10:=(div_le_iff₀ (by positivity)).2 (by linarith only [cube])
  have keep:(9/10:ℝ)*‖prior.B.charpoly.discr‖≤‖start.B.charpoly.discr‖:=
    (mul_le_mul_of_nonneg_right (by linarith only [frac] : (9/10:ℝ)≤1-1/(500*(p.n:ℝ)^3)) (norm_nonneg _)).trans initialDisc
  have sGain:=retained_discriminant_potential p prior start nz0 same keep
  have pos:(0:ℝ)≤(k:ℝ)*(paperM p.n p.depth:ℝ)/25:=by positivity
  have floor:Real.log ‖base.charpoly.discr‖-2≤potential p current:=by linarith only [led.gain,sGain,gained,pos,Nat.cast_nonneg j (α:=ℝ)]
  have window:=bootstrap_from_derived_floor p A base current cp.stored.seed.input_bound cp.stored.seed.perturbation cp.stored.seed.discriminant nz
    (show ‖current.B‖≤2 by linarith only [norm]) (proxy.trans (mul_le_mul_of_nonneg_right Tbound (eta_positive p).le)) floor
  exact ⟨norm,window.2.2.2.1.le,by linarith only [window.1,p.delta_positive],accepted_correction_budget cp acc used _ _ first motion,rank,count⟩
end NLARootBatch.Log.Pack
end
