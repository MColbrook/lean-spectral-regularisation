module

/- Attributed source port of CauchyQuotientBatchControlWork; original pinned source SHA256 82787dfcc25902758b075461d14e8b33e7fac6bb55fc7f2d314d33f6349cfa76. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyQuotientBatchInvariantWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyQuotientBatchControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLACauchyQuotientBatchProgram NLAFFTClientCauchyQuotientBatchInvariant

theorem setup_cached (rows n denominator source output arena : ℕ) (s : MachineState)
    (h0 : s.indices 0=rows) (h1 : s.indices 1=n) (h15 : s.indices 15=source)
    (h16 : s.indices 16=denominator) (h17 : s.indices 17=output) (h18 : s.indices 18=arena) :
    Cached rows n denominator source output arena 0 (run setupAssignments s) := by
  constructor <;> simp [setupAssignments,run,applyAssignment,destination,value,h0,h1,h15,h16,h17,h18,Nat.mul_comm]

theorem row_ready (rows n denominator source output arena row : ℕ) (s : MachineState)
    (h : Cached rows n denominator source output arena row s) :
    let t:=run rowAssignments {s with pc:=0}
    t.indices 0=n ∧ t.indices 15=source+row*(2*n) ∧ t.indices 16=denominator ∧
      t.indices 17=output+row*(2*n) := by
  simp [rowAssignments,run,applyAssignment,destination,value,h.count_eq,h.denominator_eq,h.source_cursor,
    h.output_cursor,h.zero_eq]

theorem return_ready (rows n denominator source output arena row : ℕ) (s : MachineState)
    (h : Cached rows n denominator source output arena row s) :
    let t:=run returnAssignments {s with pc:=0}
    t.indices 0=rows ∧ t.indices 1=n ∧ t.indices 15=output ∧ t.indices 16=output+row*(2*n) := by
  simp [returnAssignments,run,applyAssignment,destination,value,h.rows_eq,h.count_eq,h.output_eq,h.output_cursor,h.zero_eq]

theorem assignments_high (xs : List Assignment)
    (hx : xs=setupAssignments ∨ xs=rowAssignments ∨ xs=advanceAssignments ∨ xs=returnAssignments)
    (s : MachineState) (i : ℕ) (hi : 36200 ≤ i) : (run xs s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hd : ∀ a∈xs,destination a<36200 := by
    rcases hx with rfl|rfl|rfl|rfl <;> simp [setupAssignments,rowAssignments,advanceAssignments,returnAssignments,destination]
  have h:=hd a ha
  omega

theorem row_cached (rows n denominator source output arena row : ℕ) (s : MachineState)
    (h : Cached rows n denominator source output arena row s) :
    Cached rows n denominator source output arena row (run rowAssignments s) := by
  apply cached_transfer rows n denominator source output arena row s _ h
  intro i hi
  apply run_index_outside
  intro a ha
  have hd : ∀ a∈rowAssignments,destination a<36000:=by simp [rowAssignments,destination]
  have he:=hd a ha
  omega

theorem advance_cached (rows n denominator source output arena row : ℕ) (s : MachineState)
    (h : Cached rows n denominator source output arena row s) :
    Cached rows n denominator source output arena (row+1)
      (countedLoopBump (run advanceAssignments s) 36006 36098 (address 1)) := by
  constructor <;> simp [advanceAssignments,run,applyAssignment,destination,value,countedLoopBump,
    h.rows_eq,h.count_eq,h.denominator_eq,h.source_eq,h.output_eq,h.arena_eq,h.counter_eq,h.source_cursor,
      h.output_cursor,h.stride_eq,h.zero_eq,h.one_eq,Nat.add_mul,Nat.add_assoc]

theorem setup_execute (rows n denominator source output arena : ℕ) (s : MachineState)
    (hp : s.pc=0) (h0 : s.indices 0=rows) (h1 : s.indices 1=n) (h15 : s.indices 15=source)
    (h16 : s.indices 16=denominator) (h17 : s.indices 17=output) (h18 : s.indices 18=arena) :
    ∃ t,execute (batchProgram) 14 s=some t ∧ t.pc=address 1 ∧
      Invariant rows n denominator source output arena s 0 t := by
  let initial : MachineState:={s with pc:=0}
  let u:=run setupAssignments initial
  obtain ⟨he,hh,_⟩:=program_correct setupAssignments initial rfl
  have hStart : s.pc=address 0:=by simpa [address] using hp
  have hExec:=execute_call 0 1 (program setupAssignments) (by decide) rfl s u hStart setupAssignments.length he hh
  refine ⟨callResult 0 1 u,by simpa [setupAssignments] using hExec,rfl,?_,?_,?_,?_,?_⟩
  · exact cached_transfer rows n denominator source output arena 0 u _
      (setup_cached rows n denominator source output arena initial h0 h1 h15 h16 h17 h18) (fun _ _=>rfl)
  · intro row hr
    omega
  · intro z _
    exact congrFun (run_memory setupAssignments initial) z
  · intro i hi
    exact assignments_high setupAssignments (Or.inl rfl) initial i hi
  · intro i _
    exact congrFun (run_reals setupAssignments initial) i

theorem advance_execute (rows n denominator source output arena row : ℕ) (s : MachineState)
    (hp : s.pc=address 4) (h : Cached rows n denominator source output arena row s) :
    ∃ t,execute (batchProgram) 3 s=some t ∧
      (batchProgram)[t.pc]?=some (.indexAdd 36006 36006 36098 (address 1)) ∧
      t.indices 36006=row ∧ t.indices 36000=rows ∧ t.indices 36098=1 ∧
      Cached rows n denominator source output arena (row+1) (countedLoopBump t 36006 36098 (address 1)) ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧ (∀ i,36200 ≤ i → t.indices i=s.indices i) := by
  let initial : MachineState:={s with pc:=0}
  let u:=run advanceAssignments initial
  obtain ⟨he,hh,_⟩:=program_correct advanceAssignments initial rfl
  have hExec:=execute_call 4 5 (program advanceAssignments) (by decide) rfl s u hp advanceAssignments.length he hh
  refine ⟨callResult 4 5 u,by simpa [advanceAssignments] using hExec,bump_instruction,?_,?_,?_,?_,
    run_memory advanceAssignments initial,run_reals advanceAssignments initial,?_⟩
  · simpa [u,initial,callResult,relocateState,advanceAssignments,run,applyAssignment,destination,value] using h.counter_eq
  · simpa [u,initial,callResult,relocateState,advanceAssignments,run,applyAssignment,destination,value] using h.rows_eq
  · simpa [u,initial,callResult,relocateState,advanceAssignments,run,applyAssignment,destination,value] using h.one_eq
  · have hi:=cached_transfer rows n denominator source output arena row s initial h (fun _ _=>rfl)
    exact cached_transfer rows n denominator source output arena (row+1)
      (countedLoopBump u 36006 36098 (address 1)) _
        (advance_cached rows n denominator source output arena row initial hi) (fun _ _=>rfl)
  · intro i hi
    exact assignments_high advanceAssignments (Or.inr (Or.inr (Or.inl rfl))) initial i hi

end NLAFFTClientCauchyQuotientBatchControl
