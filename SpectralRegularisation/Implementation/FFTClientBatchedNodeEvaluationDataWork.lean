module

/- Attributed source port of BatchedNodeEvaluationDataWork; original pinned source SHA256 439e3bf1c1197e6ef12def1766dfd82d17d2dd6590464c09219021cea93da667. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayInterpolationCopyWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Ordinary polynomial/node input to the old executed MP kernel, followed
by a real executed copy into a persistent point-value vector. -/
noncomputable section
namespace NLAFFTClientBatchedNodeEvaluationData
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment :=
  [.literal 35399 0,.add 35300 0 35399,.add 35301 1 35399,.add 35302 15 35399,
    .add 35303 16 35399,.add 35304 17 35399,.add 35305 18 35399,.literal 35398 2,.add 17 35305 35399]
def copyAssignments : List Assignment :=
  [.mul 0 35301 35398,.add 15 2636 35399,.add 16 35304 35399]
def returnAssignments : List Assignment :=
  [.add 0 35301 35399,.add 15 35304 35399,.mul 35350 35301 35398,.add 16 35304 35350]

structure Cached (count points source nodes output arena : ℕ) (s : MachineState) : Prop where
  count_eq : s.indices 35300=count
  points_eq : s.indices 35301=points
  source_eq : s.indices 35302=source
  nodes_eq : s.indices 35303=nodes
  output_eq : s.indices 35304=output
  arena_eq : s.indices 35305=arena
  zero_eq : s.indices 35399=0
  two_eq : s.indices 35398=2

theorem setup_length : setupAssignments.length=9:=by decide
theorem copy_length : copyAssignments.length=3:=by decide
theorem return_length : returnAssignments.length=4:=by decide

theorem setup_values (count points source nodes output arena : ℕ) (s : MachineState)
    (h0 : s.indices 0=count) (h1 : s.indices 1=points) (h15 : s.indices 15=source)
    (h16 : s.indices 16=nodes) (h17 : s.indices 17=output) (h18 : s.indices 18=arena) :
    let t:=run setupAssignments s
    Cached count points source nodes output arena t ∧ t.indices 0=count ∧ t.indices 1=points ∧
      t.indices 15=source ∧ t.indices 16=nodes ∧ t.indices 17=arena := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · constructor <;> simp [setupAssignments,run,applyAssignment,destination,value,h0,h1,h15,h16,h17,h18]
  all_goals simp [setupAssignments,run,applyAssignment,destination,value,h0,h1,h15,h16,h17,h18]

theorem cached_transfer (count points source nodes output arena : ℕ) (s t : MachineState)
    (h : Cached count points source nodes output arena s)
    (hi : ∀ i,35300 ≤ i → t.indices i=s.indices i) : Cached count points source nodes output arena t := by
  constructor
  · exact (hi _ (by decide)).trans h.count_eq
  · exact (hi _ (by decide)).trans h.points_eq
  · exact (hi _ (by decide)).trans h.source_eq
  · exact (hi _ (by decide)).trans h.nodes_eq
  · exact (hi _ (by decide)).trans h.output_eq
  · exact (hi _ (by decide)).trans h.arena_eq
  · exact (hi _ (by decide)).trans h.zero_eq
  · exact (hi _ (by decide)).trans h.two_eq

theorem copy_values (count points source nodes output arena : ℕ) (s : MachineState)
    (h : Cached count points source nodes output arena s) :
    let t:=run copyAssignments s
    t.indices 0=2*points ∧ t.indices 15=s.indices 2636 ∧ t.indices 16=output := by
  simp [copyAssignments,run,applyAssignment,destination,value,h.points_eq,h.output_eq,h.two_eq,h.zero_eq,Nat.mul_comm]

theorem return_values (count points source nodes output arena : ℕ) (s : MachineState)
    (h : Cached count points source nodes output arena s) :
    let t:=run returnAssignments s
    t.indices 0=points ∧ t.indices 15=output ∧ t.indices 16=output+2*points := by
  simp [returnAssignments,run,applyAssignment,destination,value,h.points_eq,h.output_eq,h.two_eq,h.zero_eq,Nat.mul_comm]

theorem assignments_high (xs : List Assignment)
    (hx : xs=setupAssignments ∨ xs=copyAssignments ∨ xs=returnAssignments)
    (s : MachineState) (i : ℕ) (hi : 35500 ≤ i) : (run xs s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hd : ∀ a∈xs,destination a<35500:=by
    rcases hx with rfl|rfl|rfl <;> simp [setupAssignments,copyAssignments,returnAssignments,destination]
  have he:=hd a ha
  omega

theorem copy_cached (count points source nodes output arena : ℕ) (s : MachineState)
    (h : Cached count points source nodes output arena s) :
    Cached count points source nodes output arena (run copyAssignments s) := by
  apply cached_transfer count points source nodes output arena s _ h
  intro i hi
  apply run_index_outside
  intro a ha
  have hd : ∀ a∈copyAssignments,destination a<35300:=by simp [copyAssignments,destination]
  have he:=hd a ha
  omega

end NLAFFTClientBatchedNodeEvaluationData
