module

/- Attributed source port of CauchyNodeProductDataWork; original pinned source SHA256 6c7c91030ed02d4c3e03e6d8df9d8e005c228832b089cb7062ad205b4941988b. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialProductTreeWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayInterpolationCopyWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Ordinary-node product tree with its actual result copied into a
persistent n+1-word coefficient vector before reusable tree scratch. -/
noncomputable section
namespace NLAFFTClientCauchyNodeProductData
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment :=
  [.literal 35099 0,.add 35000 0 35099,.add 35001 15 35099,.add 35002 16 35099,
    .add 35003 17 35099,.literal 35098 1,.literal 35097 2,.add 35004 35000 35098]
def copyAssignments : List Assignment :=
  [.mul 0 35004 35097,.add 15 2206 35099,.add 16 35002 35099]
def returnAssignments : List Assignment :=
  [.add 0 35004 35099,.add 15 35002 35099,.mul 35050 35004 35097,.add 16 35002 35050]

structure Cached (n nodes output arena : ℕ) (s : MachineState) : Prop where
  count_eq : s.indices 35000=n
  nodes_eq : s.indices 35001=nodes
  output_eq : s.indices 35002=output
  arena_eq : s.indices 35003=arena
  capacity_eq : s.indices 35004=n+1
  zero_eq : s.indices 35099=0
  one_eq : s.indices 35098=1
  two_eq : s.indices 35097=2

theorem setup_length : setupAssignments.length=8:=by decide
theorem copy_length : copyAssignments.length=3:=by decide
theorem return_length : returnAssignments.length=4:=by decide

theorem setup_values (n nodes output arena : ℕ) (s : MachineState)
    (h0 : s.indices 0=n) (h15 : s.indices 15=nodes) (h16 : s.indices 16=output) (h17 : s.indices 17=arena) :
    Cached n nodes output arena (run setupAssignments s) := by
  constructor <;> simp [setupAssignments,run,applyAssignment,destination,value,h0,h15,h16,h17]

theorem cached_transfer (n nodes output arena : ℕ) (s t : MachineState) (h : Cached n nodes output arena s)
    (hi : ∀ i,35000 ≤ i → t.indices i=s.indices i) : Cached n nodes output arena t := by
  constructor
  · exact (hi _ (by decide)).trans h.count_eq
  · exact (hi _ (by decide)).trans h.nodes_eq
  · exact (hi _ (by decide)).trans h.output_eq
  · exact (hi _ (by decide)).trans h.arena_eq
  · exact (hi _ (by decide)).trans h.capacity_eq
  · exact (hi _ (by decide)).trans h.zero_eq
  · exact (hi _ (by decide)).trans h.one_eq
  · exact (hi _ (by decide)).trans h.two_eq

theorem copy_values (n nodes output arena : ℕ) (s : MachineState) (h : Cached n nodes output arena s) :
    let t:=run copyAssignments s
    t.indices 0=2*(n+1) ∧ t.indices 15=s.indices 2206 ∧ t.indices 16=output := by
  simp [copyAssignments,run,applyAssignment,destination,value,h.capacity_eq,h.output_eq,h.two_eq,h.zero_eq,Nat.mul_comm]

theorem return_values (n nodes output arena : ℕ) (s : MachineState) (h : Cached n nodes output arena s) :
    let t:=run returnAssignments s
    t.indices 0=n+1 ∧ t.indices 15=output ∧ t.indices 16=output+2*(n+1) := by
  simp [returnAssignments,run,applyAssignment,destination,value,h.capacity_eq,h.output_eq,h.two_eq,h.zero_eq,Nat.mul_comm]

theorem assignments_high (xs : List Assignment)
    (hx : xs=setupAssignments ∨ xs=copyAssignments ∨ xs=returnAssignments)
    (s : MachineState) (i : ℕ) (hi : 35200 ≤ i) : (run xs s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hd : ∀ a∈xs,destination a<35200:=by
    rcases hx with rfl|rfl|rfl <;> simp [setupAssignments,copyAssignments,returnAssignments,destination]
  have he:=hd a ha
  omega

theorem copy_cached (n nodes output arena : ℕ) (s : MachineState) (h : Cached n nodes output arena s) :
    Cached n nodes output arena (run copyAssignments s) := by
  apply cached_transfer n nodes output arena s _ h
  intro i hi
  apply run_index_outside
  intro a ha
  have hd : ∀ a∈copyAssignments,destination a<35000:=by simp [copyAssignments,destination]
  have he:=hd a ha
  omega

end NLAFFTClientCauchyNodeProductData
