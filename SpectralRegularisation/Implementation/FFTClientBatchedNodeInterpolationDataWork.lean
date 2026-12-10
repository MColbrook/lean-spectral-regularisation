module

/- Attributed source port of BatchedNodeInterpolationDataWork; original pinned source SHA256 67f14d45a6e30dcac5e903d40e09a0c6ff974d6f9b3854583029e8d8b7b38f65. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayInterpolationCopyWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Ordinary arbitrary-node scalar interpolation with persistent output
before a reusable scratch arena. Existing interpolation and copy programs
are imported with zero repeated proof credit. -/
noncomputable section
namespace NLAFFTClientBatchedNodeInterpolationData
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment :=
  [.literal 34099 0,.add 34000 0 34099,.add 34001 15 34099,.add 34002 16 34099,
    .add 34003 17 34099,.add 34004 18 34099,.literal 34098 2,.add 17 34004 34099]

def copyAssignments : List Assignment :=
  [.mul 0 34000 34098,.add 15 3116 34099,.add 16 34003 34099]

def returnAssignments : List Assignment :=
  [.add 0 34000 34099,.add 15 34003 34099,.mul 34050 34000 34098,.add 16 34003 34050]

structure Cached (n nodes values output arena : ℕ) (s : MachineState) : Prop where
  count_eq : s.indices 34000=n
  nodes_eq : s.indices 34001=nodes
  values_eq : s.indices 34002=values
  output_eq : s.indices 34003=output
  arena_eq : s.indices 34004=arena
  zero_eq : s.indices 34099=0
  two_eq : s.indices 34098=2

theorem setup_length : setupAssignments.length=8 := by decide
theorem copy_length : copyAssignments.length=3 := by decide
theorem return_length : returnAssignments.length=4 := by decide

theorem cached_transfer (n nodes values output arena : ℕ) (s t : MachineState)
    (h : Cached n nodes values output arena s)
    (hi : ∀ i,34000 ≤ i → t.indices i=s.indices i) : Cached n nodes values output arena t := by
  constructor
  · exact (hi _ (by decide)).trans h.count_eq
  · exact (hi _ (by decide)).trans h.nodes_eq
  · exact (hi _ (by decide)).trans h.values_eq
  · exact (hi _ (by decide)).trans h.output_eq
  · exact (hi _ (by decide)).trans h.arena_eq
  · exact (hi _ (by decide)).trans h.zero_eq
  · exact (hi _ (by decide)).trans h.two_eq

theorem setup_values (n nodes values output arena : ℕ) (s : MachineState)
    (h0 : s.indices 0=n) (h15 : s.indices 15=nodes) (h16 : s.indices 16=values)
    (h17 : s.indices 17=output) (h18 : s.indices 18=arena) :
    let t:=run setupAssignments s
    Cached n nodes values output arena t ∧ t.indices 0=n ∧ t.indices 15=nodes ∧
      t.indices 16=values ∧ t.indices 17=arena := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · constructor <;> simp [setupAssignments,run,applyAssignment,destination,value,h0,h15,h16,h17,h18]
  all_goals simp [setupAssignments,run,applyAssignment,destination,value,h0,h15,h16,h17,h18]

theorem copy_values (n nodes values output arena : ℕ) (s : MachineState)
    (h : Cached n nodes values output arena s) :
    let t:=run copyAssignments s
    t.indices 0=2*n ∧ t.indices 15=s.indices 3116 ∧ t.indices 16=output := by
  simp [copyAssignments,run,applyAssignment,destination,value,h.count_eq,h.output_eq,h.two_eq,h.zero_eq,Nat.mul_comm]

theorem return_values (n nodes values output arena : ℕ) (s : MachineState)
    (h : Cached n nodes values output arena s) :
    let t:=run returnAssignments s
    t.indices 0=n ∧ t.indices 15=output ∧ t.indices 16=output+2*n := by
  simp [returnAssignments,run,applyAssignment,destination,value,h.count_eq,h.output_eq,h.two_eq,h.zero_eq,Nat.mul_comm]

theorem assignments_high (xs : List Assignment)
    (hx : xs=setupAssignments ∨ xs=copyAssignments ∨ xs=returnAssignments)
    (s : MachineState) (i : ℕ) (hi : 34200 ≤ i) : (run xs s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hd : ∀ a∈xs,destination a<34200 := by
    rcases hx with rfl|rfl|rfl <;> simp [setupAssignments,copyAssignments,returnAssignments,destination]
  have h:=hd a ha
  omega

theorem copy_cached (n nodes values output arena : ℕ) (s : MachineState)
    (h : Cached n nodes values output arena s) :
    Cached n nodes values output arena (run copyAssignments s) := by
  apply cached_transfer n nodes values output arena s _ h
  intro i hi
  apply run_index_outside
  intro a ha
  have hd : ∀ a∈copyAssignments,destination a<34000 := by simp [copyAssignments,destination]
  have he:=hd a ha
  omega

end NLAFFTClientBatchedNodeInterpolationData
