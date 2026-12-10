module

public import SpectralRegularisation.Implementation.RootBatchRecurrentNumericalWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation NLARootIndividualReference NLARootBatch.PricedIteration
open scoped Matrix.Norms.L2Operator
structure AcceptedLedger (p:Parameters)(start point:Point p.n)(k:ℕ)(poles:Fin p.n→ℂ):Prop where
  discrepancy:frob ((point.B-start.B)-(point.E-start.E))≤(k:ℝ)*eta p
  motion:‖point.B-start.B‖≤2*(k:ℝ)*p.radius
  simple:point.B.charpoly.discr≠0
  gain:potential p start+(k:ℝ)*(paperM p.n p.depth:ℝ)/25≤potential p point
  floor:∀i,((2:ℝ)^(NLARootBatch.ReferenceStarter.starterEvaluationBits p+k*(60*p.L)))⁻¹≤‖point.B.charpoly.eval (poles i)‖
theorem AcceptedLedger.extend {p:Parameters}{start now next:Point p.n}{k:ℕ}{v:Fin p.n→ℂ}
    (prior:AcceptedLedger p start now k v)
    (err:frob ((next.B-now.B)-(next.E-now.E))≤eta p)(motion:‖next.B-now.B‖≤2*p.radius)
    (simple:next.B.charpoly.discr≠0)(gain:potential p now+(paperM p.n p.depth:ℝ)/25≤potential p next)
    (floor:∀i,((2:ℝ)^(NLARootBatch.ReferenceStarter.starterEvaluationBits p+(k+1)*(60*p.L)))⁻¹≤‖next.B.charpoly.eval (v i)‖):
    AcceptedLedger p start next (k+1) v:=by
  refine ⟨?_,?_,simple,?_,floor⟩
  · have regroup:((next.B-start.B)-(next.E-start.E))=((now.B-start.B)-(now.E-start.E))+((next.B-now.B)-(next.E-now.E)):=by abel
    rw [regroup]
    apply (frob_add_le _ _).trans
    norm_cast
    push_cast
    linarith only [prior.discrepancy,err]
  · have regroup:next.B-start.B=(now.B-start.B)+(next.B-now.B):=by abel
    rw [regroup]
    apply (norm_add_le _ _).trans
    push_cast
    linarith only [prior.motion,motion]
  · push_cast
    linarith only [prior.gain,gain]
theorem AcceptedLedger.initial {p:Parameters}(start:Point p.n)(v:Fin p.n→ℂ)(nz:start.B.charpoly.discr≠0)
    (floor:∀i,((2:ℝ)^NLARootBatch.ReferenceStarter.starterEvaluationBits p)⁻¹≤‖start.B.charpoly.eval (v i)‖):
    AcceptedLedger p start start 0 v:=by
  refine ⟨by simp [frob_zero],by simp,nz,by simp,?_⟩
  simpa using floor
theorem AcceptedLedger.query_window {p:Parameters}{A base:CMatrix p.n}{j k:ℕ}{s:MachineState}{start now:Point p.n}{v:Fin p.n→ℂ}
    (h:AcceptedLedger p start now k v)(cp:IndividualCheckpoint p A base j s)(fast:accelerated p)(within:k≤paperK p.n)
    (same:start.E=physicalE p.n s)(first:frob (start.B-physicalB p.n s)≤eta p)
    (retained:(1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n s).charpoly.discr‖≤‖start.B.charpoly.discr‖):
    ‖now.B‖≤3/2 ∧ G0 p≤‖now.B.charpoly.discr‖ ∧ frob now.E≤p.delta ∧
      ‖now.B-A‖+eta p<p.delta/3 ∧ k+1≤p.n ∧ k≤T p:=
  accepted_before_next_query cp fast within start now same first h.discrepancy h.motion h.simple retained h.gain
end NLARootBatch.Log.Pack
end
