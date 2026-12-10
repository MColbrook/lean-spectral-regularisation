module

/- Attributed source port of BatchedNodeInterpolationControlWork; original pinned source SHA256 a12f381fb2a46811552a4c05b0966ec82233de7ed4bebfca32c7d37f2a773941. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeInterpolationInvariantWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedNodeInterpolationControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedNodeInterpolationProgram NLAFFTClientBatchedNodeInterpolationInvariant

theorem setup_cached (rows n nodes values output arena : ℕ) (s : MachineState)
    (h0 : s.indices 0=rows) (h1 : s.indices 1=n) (h15 : s.indices 15=nodes)
    (h16 : s.indices 16=values) (h17 : s.indices 17=output) (h18 : s.indices 18=arena) :
    Cached rows n nodes values output arena 0 (run setupAssignments s) := by
  constructor <;> simp [setupAssignments,run,applyAssignment,destination,value,h0,h1,h15,h16,h17,h18,Nat.mul_comm]

theorem row_ready (rows n nodes values output arena row : ℕ) (s : MachineState)
    (h : Cached rows n nodes values output arena row s) :
    let t:=run rowAssignments {s with pc:=0}
    t.indices 0=n ∧ t.indices 15=nodes ∧ t.indices 16=values+row*(2*n) ∧
      t.indices 17=output+row*(2*n) ∧ t.indices 18=arena := by
  simp [rowAssignments,run,applyAssignment,destination,value,h.count_eq,h.nodes_eq,h.values_cursor,
    h.output_cursor,h.arena_eq,h.zero_eq]

theorem return_ready (rows n nodes values output arena row : ℕ) (s : MachineState)
    (h : Cached rows n nodes values output arena row s) :
    let t:=run returnAssignments {s with pc:=0}
    t.indices 0=rows ∧ t.indices 1=n ∧ t.indices 15=output ∧ t.indices 16=output+row*(2*n) := by
  simp [returnAssignments,run,applyAssignment,destination,value,h.rows_eq,h.count_eq,h.output_eq,h.output_cursor,h.zero_eq]

theorem assignments_high (xs : List Assignment)
    (hx : xs=setupAssignments ∨ xs=rowAssignments ∨ xs=advanceAssignments ∨ xs=returnAssignments)
    (s : MachineState) (i : ℕ) (hi : 34700 ≤ i) : (run xs s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hd : ∀ a∈xs,destination a<34700 := by
    rcases hx with rfl|rfl|rfl|rfl <;> simp [setupAssignments,rowAssignments,advanceAssignments,returnAssignments,destination]
  have h:=hd a ha
  omega

theorem row_cached (rows n nodes values output arena row : ℕ) (s : MachineState)
    (h : Cached rows n nodes values output arena row s) :
    Cached rows n nodes values output arena row (run rowAssignments s) := by
  apply cached_transfer rows n nodes values output arena row s _ h
  intro i hi
  apply run_index_outside
  intro a ha
  have hd : ∀ a∈rowAssignments,destination a<34500:=by simp [rowAssignments,destination]
  have he:=hd a ha
  omega

theorem advance_cached (K rows n nodes values output arena row : ℕ) (s : MachineState)
    (h : Cached rows n nodes values output arena row s) :
    Cached rows n nodes values output arena (row+1)
      (countedLoopBump (run advanceAssignments s) 34506 34598 (address K 1)) := by
  constructor <;> simp [advanceAssignments,run,applyAssignment,destination,value,countedLoopBump,
    h.rows_eq,h.count_eq,h.nodes_eq,h.values_eq,h.output_eq,h.arena_eq,h.counter_eq,h.values_cursor,
      h.output_cursor,h.stride_eq,h.zero_eq,h.one_eq,Nat.add_mul,Nat.add_assoc]

theorem setup_execute (K rows n nodes values output arena : ℕ) (points : ℕ → ℂ) (s : MachineState)
    (hp : s.pc=0) (h0 : s.indices 0=rows) (h1 : s.indices 1=n) (h15 : s.indices 15=nodes)
    (h16 : s.indices 16=values) (h17 : s.indices 17=output) (h18 : s.indices 18=arena) :
    ∃ t,execute (batchProgram K) 14 s=some t ∧ t.pc=address K 1 ∧
      Invariant K rows n nodes values output arena points s 0 t := by
  let initial : MachineState:={s with pc:=0}
  let u:=run setupAssignments initial
  obtain ⟨he,hh,_⟩:=program_correct setupAssignments initial rfl
  have hStart : s.pc=address K 0:=by simpa [address] using hp
  have hExec:=execute_call K 0 1 (program setupAssignments) (by decide) rfl s u hStart setupAssignments.length he hh
  refine ⟨callResult K 0 1 u,by simpa [setupAssignments] using hExec,rfl,?_,?_,?_,?_,?_⟩
  · exact cached_transfer rows n nodes values output arena 0 u _
      (setup_cached rows n nodes values output arena initial h0 h1 h15 h16 h17 h18) (fun _ _=>rfl)
  · intro row hr
    omega
  · intro z _ _
    exact congrFun (run_memory setupAssignments initial) z
  · intro i hi
    exact assignments_high setupAssignments (Or.inl rfl) initial i hi
  · intro i _
    exact congrFun (run_reals setupAssignments initial) i

theorem advance_execute (K rows n nodes values output arena row : ℕ) (s : MachineState)
    (hp : s.pc=address K 4) (h : Cached rows n nodes values output arena row s) :
    ∃ t,execute (batchProgram K) 3 s=some t ∧
      (batchProgram K)[t.pc]?=some (.indexAdd 34506 34506 34598 (address K 1)) ∧
      t.indices 34506=row ∧ t.indices 34500=rows ∧ t.indices 34598=1 ∧
      Cached rows n nodes values output arena (row+1) (countedLoopBump t 34506 34598 (address K 1)) ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧ (∀ i,34700 ≤ i → t.indices i=s.indices i) := by
  let initial : MachineState:={s with pc:=0}
  let u:=run advanceAssignments initial
  obtain ⟨he,hh,_⟩:=program_correct advanceAssignments initial rfl
  have hExec:=execute_call K 4 5 (program advanceAssignments) (by decide) rfl s u hp advanceAssignments.length he hh
  refine ⟨callResult K 4 5 u,by simpa [advanceAssignments] using hExec,bump_instruction K,?_,?_,?_,?_,
    run_memory advanceAssignments initial,run_reals advanceAssignments initial,?_⟩
  · simpa [u,initial,callResult,relocateState,advanceAssignments,run,applyAssignment,destination,value] using h.counter_eq
  · simpa [u,initial,callResult,relocateState,advanceAssignments,run,applyAssignment,destination,value] using h.rows_eq
  · simpa [u,initial,callResult,relocateState,advanceAssignments,run,applyAssignment,destination,value] using h.one_eq
  · have hi:=cached_transfer rows n nodes values output arena row s initial h (fun _ _=>rfl)
    exact cached_transfer rows n nodes values output arena (row+1)
      (countedLoopBump u 34506 34598 (address K 1)) _
        (advance_cached K rows n nodes values output arena row initial hi) (fun _ _=>rfl)
  · intro i hi
    exact assignments_high advanceAssignments (Or.inr (Or.inr (Or.inl rfl))) initial i hi

end NLAFFTClientBatchedNodeInterpolationControl
