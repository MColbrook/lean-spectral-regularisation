module

/- Attributed source port of PolynomialMatrixCoefficientControlWork; original pinned source SHA256 61b2495934aec30d911d506e0bda5a6666f4b7b99b24278b25da0ccdf545ca69. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMatrixCoefficientDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialMatrixCoefficientControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialMatrixCoefficientProgram NLAFFTClientPolynomialMatrixCoefficientData
variable {q R : ℕ}

theorem assignments_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (b next : ℕ) (assignments : List Assignment) (hb : b<11)
    (hBlock : block K scheme b=call K scheme b next (NLANaturalIndexCode.program assignments))
    (hLow : ∀ a∈assignments, destination a<10000)
    (k N a bbase B : ℕ) (s : MachineState) (hpc : s.pc=address K scheme b)
    (hc : Cached k N a bbase B s) :
    ∃ t, execute (coefficientProgram K scheme) (assignments.length+1) s=some t ∧
      t.pc=address K scheme next ∧ Cached k N a bbase B t ∧
      t=callResult K scheme b next (run assignments {s with pc:=0}) ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 10000 ≤ i → t.indices i=s.indices i) := by
  let initial : MachineState := {s with pc:=0}
  let u := run assignments initial
  obtain ⟨he,hh,hp⟩ := program_correct assignments initial rfl
  have hExec := execute_call K scheme b next (NLANaturalIndexCode.program assignments)
    hb hBlock s u hpc assignments.length he hh
  have hi (i : ℕ) (h : 10000 ≤ i) : (callResult K scheme b next u).indices i=s.indices i := by
    apply run_index_outside
    intro e he
    have hlt := hLow e he
    omega
  exact ⟨callResult K scheme b next u,hExec,rfl,cached_transfer k N a bbase B s _ hc hi,
    rfl,run_memory assignments initial,run_reals assignments initial,hi⟩

theorem setup_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (k N a b B : ℕ) (s : MachineState) (hpc : s.pc=address K scheme 0)
    (hk : s.indices 0=k) (hN : s.indices 1=N) (ha : s.indices 15=a)
    (hb : s.indices 16=b) (hB : s.indices 17=B) :
    ∃ t, execute (coefficientProgram K scheme) 22 s=some t ∧
      t.pc=address K scheme 1 ∧ Cached k N a b B t ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 10080 ≤ i → t.indices i=s.indices i) := by
  let initial : MachineState := {s with pc:=0}
  let u := run setupAssignments initial
  obtain ⟨he,hh,hp⟩ := program_correct setupAssignments initial rfl
  have hExec := execute_call K scheme 0 1 (NLANaturalIndexCode.program setupAssignments)
    (by decide) rfl s u hpc setupAssignments.length he hh
  refine ⟨callResult K scheme 0 1 u,by simpa [setupAssignments] using hExec,rfl,?_,
    run_memory setupAssignments initial,run_reals setupAssignments initial,?_⟩
  · rcases setup_cached k N a b B initial hk hN ha hb hB with
      ⟨hk,hN,ha,hb,hB,hCells,hPoints,hLeft,hRight,hProduct,hOutput,hNodes,hArena,h0,h1,h2,hWords⟩
    exact ⟨hk,hN,ha,hb,hB,hCells,hPoints,hLeft,hRight,hProduct,hOutput,hNodes,hArena,h0,h1,h2,hWords⟩
  · intro i hi
    change (run setupAssignments initial).indices i=initial.indices i
    apply run_index_outside
    simp only [setupAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro e he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [destination] <;> omega

theorem left_ready (k N a b B : ℕ) (s : MachineState) (hc : Cached k N a b B s) :
    let u := run leftAssignments {s with pc:=0}
    u.indices 0=k*k ∧ u.indices 1=N ∧ u.indices 2=samples N ∧
      u.indices 15=a ∧ u.indices 16=leftBase B k N ∧
      u.indices 18=nodeBase B k N ∧ u.indices 17=scalarArena B k N := by
  simp [leftAssignments,run,applyAssignment,destination,value,hc.cells,hc.coefficientCount,
    hc.points,hc.leftCoefficientBase,hc.leftValues,hc.nodes,hc.arena,hc.zero]

theorem right_ready (k N a b B : ℕ) (s : MachineState) (hc : Cached k N a b B s) :
    let u := run rightAssignments {s with pc:=0}
    u.indices 0=k*k ∧ u.indices 1=N ∧ u.indices 2=samples N ∧
      u.indices 15=b ∧ u.indices 16=rightBase B k N ∧
      u.indices 18=nodeBase B k N ∧ u.indices 17=scalarArena B k N := by
  simp [rightAssignments,run,applyAssignment,destination,value,hc.cells,hc.coefficientCount,
    hc.points,hc.rightCoefficientBase,hc.rightValues,hc.nodes,hc.arena,hc.zero]

theorem point_ready (k N a b B : ℕ) (s : MachineState) (hc : Cached k N a b B s) :
    let u := run pointAssignments {s with pc:=0}
    u.indices 0=k ∧ u.indices 1=samples N ∧ u.indices 15=leftBase B k N ∧
      u.indices 16=rightBase B k N ∧ u.indices 17=productBase B k N := by
  simp [pointAssignments,run,applyAssignment,destination,value,hc.order,hc.points,
    hc.leftValues,hc.rightValues,hc.products,hc.zero]

theorem interpolation_ready (k N a b B : ℕ) (s : MachineState) (hc : Cached k N a b B s) :
    let u := run interpolationAssignments {s with pc:=0}
    u.indices 0=k*k ∧ u.indices 1=samples N ∧ u.indices 15=productBase B k N ∧
      u.indices 16=coefficientBase B k N := by
  simp [interpolationAssignments,run,applyAssignment,destination,value,hc.cells,hc.points,
    hc.products,hc.output,hc.zero]

theorem return_ready (k N a b B : ℕ) (s : MachineState) (hc : Cached k N a b B s) :
    let u := run returnAssignments {s with pc:=0}
    u.indices 0=k ∧ u.indices 1=samples N ∧ u.indices 16=coefficientBase B k N := by
  simp [returnAssignments,run,applyAssignment,destination,value,hc.order,hc.points,hc.output,hc.zero]

end NLAFFTClientPolynomialMatrixCoefficientControl
