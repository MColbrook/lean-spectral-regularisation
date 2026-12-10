module

public import SpectralRegularisation.Implementation.RootSeedHessenbergOuterRankWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation

structure OuterReady (n : ℕ) (s : MachineState) : Prop where
  count : s.indices 0=n
  first : s.indices 20=s.indices 19+1
  target_lower : s.indices 19+2 ≤ s.indices 21
  target_upper : s.indices 21 ≤ n
  one : s.indices 48600=1
  two : s.indices 48601=2
  hu : s.indices 16+2*(n*n) ≤ s.indices 15 ∨ s.indices 15+2*(n*n) ≤ s.indices 16
  hv : s.indices 17+2*(n*n) ≤ s.indices 15 ∨ s.indices 15+2*(n*n) ≤ s.indices 17
  uv : s.indices 17+2*(n*n) ≤ s.indices 16 ∨ s.indices 16+2*(n*n) ≤ s.indices 17

/-- An output relation constructed from native raw calls, never an input to the raw endpoint. -/
def PairTrace (n : ℕ) : ℕ → MachineState → MachineState → Prop
  | 0,s,f => f=s ∧ n ≤ s.indices 19+2
  | k+1,s,f => ∃(u : MachineState) (p q col : Fin n),
      OuterReady n s ∧ s.indices 20=p.val ∧ s.indices 21=q.val ∧ s.indices 19=col.val ∧
      p ≠ q ∧ col ≠ p ∧ col ≠ q ∧ StepOutput n s u p q col ∧
      PairTrace n k (outerControlState {u with pc:=outerAfterBase}) f

end NLARootSeedHessenbergPair
end
