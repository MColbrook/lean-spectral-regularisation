module

public import SpectralRegularisation.Implementation.RootIndividualRoundSelectorDepthWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootRecurrentSelector

/-- Charge the actual statistics, dyadic weight search and decision for an
arbitrary retained reference to a uniform quadratic/linear-level bound. -/
theorem stored_scan_cost {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {b : MachineState}
    (h : StoredRound p A base j b) (ctl : RoundControls p b) :
    ∃ (v : ℕ) (r f : MachineState),execute secondSelector v {b with pc:=0}=some f ∧ Halted secondSelector f ∧
      RoundObservation p A base j b r f ∧ v≤3000000*(p.n+1)^2*p.L := by
  obtain ⟨v,r,f,ev,hv,cost,obs⟩:=scan_stored_round h ctl
  have depth:=stored_selector_depth h obs
  have dm:=Nat.mul_le_mul_left (p.n+1) depth
  have square : p.n+1≤(p.n+1)^2:=by nlinarith
  have next : p.n*(p.n+1)≤(p.n+1)^2:=by nlinarith
  have area : (p.n+1)^2≤(p.n+1)^2*p.L:=by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((p.n+1)^2) p.level_positive
  have linear:=(square.trans area)
  have cross:=Nat.mul_le_mul_right p.L next
  have base : 1≤(p.n+1)^2*p.L:=by
    have first : 1≤(p.n+1)^2:=by nlinarith
    exact first.trans area
  exact ⟨v,r,f,ev,hv,obs,by nlinarith only [cost,dm,area,linear,cross,base]⟩

end NLARootIndividualReference
end
