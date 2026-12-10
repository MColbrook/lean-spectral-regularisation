module

public import SpectralRegularisation.Implementation.RootIndividualRoundObservationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator BigOperators

theorem sum_gain_at_least_one {n : ℕ} (w : Fin n → ℕ) {x y : ℝ} (large : 100≤n)
    (count : n≤∑ i, w i) (gain : x+(∑ i, (w i:ℝ))/100≤y) : x+1≤y := by
  have countR : (n:ℝ)≤∑ i,(w i:ℝ) := by exact_mod_cast count
  have dimR : (100:ℝ)≤n := by exact_mod_cast large
  linarith only [countR,dimR,gain]

theorem advance_stored_ledger {p : Parameters} {A base : CMatrix p.n} {j : ℕ}
    {x : Point p.n} (seed : TerminalSeed p A base) (old : TerminalLedger p base j x)
    (U : CMatrix p.n) (step : ‖U‖≤2*p.radius) {last : MachineState}
    (m : Materialized p (x.B+U) (x.E+U) last)
    (gain : potential p x+1≤potential p ⟨physicalB p.n last,physicalE p.n last⟩) :
    TerminalLedger p base (j+1) ⟨physicalB p.n last,physicalE p.n last⟩ := by
  let C:=physicalB p.n last-(x.B+U)
  have errEq : physicalE p.n last=x.E+U:=m.error
  have valEq : x.B+U+C=physicalB p.n last:=by dsimp only [C]; abel
  have prog : potential p x+1≤potential p ⟨x.B+U+C,x.E+U⟩:=by
    rw [valEq,←errEq]; exact gain
  have ok:=terminal_ledger_step seed old U C step m.small (by rw [valEq];exact m.simple) prog
  simpa only [valEq,←errEq] using ok

end NLARootIndividualReference
end
