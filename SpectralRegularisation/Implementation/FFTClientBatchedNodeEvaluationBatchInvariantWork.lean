module

/- Attributed source port of BatchedNodeEvaluationBatchInvariantWork; original pinned source SHA256 3dc14b9cd0f191dbb70952f55814c2bccc7f244fc9ea7a18cab8d92b4904390e. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeEvaluationBatchProgramWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderFrameWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedNodeEvaluationBatchInvariant
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedNodeEvaluationBatchProgram NLAFFTClientPolynomialCoefficientArrayView

structure Cached (rows count points source nodes output arena row : ℕ) (s : MachineState) : Prop where
  rows_eq : s.indices 35600=rows
  count_eq : s.indices 35601=count
  points_eq : s.indices 35610=points
  nodes_eq : s.indices 35602=nodes
  source_eq : s.indices 35603=source
  output_eq : s.indices 35604=output
  arena_eq : s.indices 35605=arena
  counter_eq : s.indices 35606=row
  source_cursor : s.indices 35607=source+row*(2*count)
  output_cursor : s.indices 35608=output+row*(2*points)
  source_stride : s.indices 35609=2*count
  output_stride : s.indices 35611=2*points
  zero_eq : s.indices 35699=0
  one_eq : s.indices 35698=1

structure Invariant (K rows count points source nodes output arena : ℕ) (nodeValues : ℕ → ℂ)
    (initial : MachineState) (row : ℕ) (s : MachineState) : Prop where
  cached : Cached rows count points source nodes output arena row s
  completed : ∀ j<row,∀ i<points,
    NLAPolynomialDegree.readComplex s.memory output (j*points+i)=
      (rowPolynomial initial.memory source count j).eval (nodeValues i)
  memoryFrame : ∀ z,(z<output ∨ output+row*(2*points) ≤ z) →
    (z<arena ∨ NLAFFTClientBatchedNodeEvaluationExecution.scratchEnd K count points arena ≤ z) → s.memory z=initial.memory z
  indexFrame : ∀ i,35800 ≤ i → s.indices i=initial.indices i
  realFrame : ∀ i,32 ≤ i → s.registers i=initial.registers i

theorem cached_transfer (rows count points source nodes output arena row : ℕ) (s t : MachineState)
    (h : Cached rows count points source nodes output arena row s)
    (hi : ∀ i,35600 ≤ i → t.indices i=s.indices i) : Cached rows count points source nodes output arena row t := by
  constructor
  · exact (hi _ (by decide)).trans h.rows_eq
  · exact (hi _ (by decide)).trans h.count_eq
  · exact (hi _ (by decide)).trans h.points_eq
  · exact (hi _ (by decide)).trans h.nodes_eq
  · exact (hi _ (by decide)).trans h.source_eq
  · exact (hi _ (by decide)).trans h.output_eq
  · exact (hi _ (by decide)).trans h.arena_eq
  · exact (hi _ (by decide)).trans h.counter_eq
  · exact (hi _ (by decide)).trans h.source_cursor
  · exact (hi _ (by decide)).trans h.output_cursor
  · exact (hi _ (by decide)).trans h.source_stride
  · exact (hi _ (by decide)).trans h.output_stride
  · exact (hi _ (by decide)).trans h.zero_eq
  · exact (hi _ (by decide)).trans h.one_eq

theorem invariant_pc (K rows count points source nodes output arena row pc : ℕ) (nodeValues : ℕ → ℂ)
    (initial s : MachineState) (h : Invariant K rows count points source nodes output arena nodeValues initial row s) :
    Invariant K rows count points source nodes output arena nodeValues initial row {s with pc:=pc} := by
  exact ⟨cached_transfer rows count points source nodes output arena row s _ h.cached (fun _ _=>rfl),
    h.completed,h.memoryFrame,h.indexFrame,h.realFrame⟩

theorem source_row_before_output (rows count source output row : ℕ) (hr : row<rows)
    (hBefore : source+rows*(2*count) ≤ output) : source+row*(2*count)+2*count ≤ output := by
  have h:=Nat.mul_le_mul_right (2*count) (show row+1 ≤ rows by omega)
  nlinarith only [h,hBefore]

theorem output_row_before_arena (rows points output arena row : ℕ) (hr : row<rows)
    (hBefore : output+rows*(2*points) ≤ arena) : output+row*(2*points)+2*points ≤ arena := by
  have h:=Nat.mul_le_mul_right (2*points) (show row+1 ≤ rows by omega)
  nlinarith only [h,hBefore]

theorem input_prefix (K rows count points source nodes output arena row : ℕ) (nodeValues : ℕ → ℂ)
    (initial s : MachineState) (h : Invariant K rows count points source nodes output arena nodeValues initial row s)
    (hBefore : output ≤ arena) : ∀ z,z<output → s.memory z=initial.memory z := by
  intro z hz
  exact h.memoryFrame z (Or.inl hz) (Or.inl (lt_of_lt_of_le hz hBefore))

end NLAFFTClientBatchedNodeEvaluationBatchInvariant
