module

/- Attributed source port of BatchedNodeInterpolationInvariantWork; original pinned source SHA256 423d4fa57e85400f387c5799d9f4c277ff63cce3b02d4e9fb5d3738fddc69400. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedNodeInterpolationProgramWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderFrameWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedNodeInterpolationInvariant
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedNodeInterpolationProgram NLAFFTClientPolynomialCoefficientArrayView

def rowValues (memory : ℕ → ℝ) (source n row i : ℕ) : ℂ:=
  NLAPolynomialDegree.readComplex memory source (row*n+i)

def rowInterpolant (n source row : ℕ) (points : ℕ → ℂ) (memory : ℕ → ℝ) : Polynomial ℂ:=
  NLAPolynomialInterpolationAlgebra.interpolant n points (rowValues memory source n row)

structure Cached (rows n nodes values output arena row : ℕ) (s : MachineState) : Prop where
  rows_eq : s.indices 34500=rows
  count_eq : s.indices 34501=n
  nodes_eq : s.indices 34502=nodes
  values_eq : s.indices 34503=values
  output_eq : s.indices 34504=output
  arena_eq : s.indices 34505=arena
  counter_eq : s.indices 34506=row
  values_cursor : s.indices 34507=values+row*(2*n)
  output_cursor : s.indices 34508=output+row*(2*n)
  stride_eq : s.indices 34509=2*n
  zero_eq : s.indices 34599=0
  one_eq : s.indices 34598=1

structure Invariant (K rows n nodes values output arena : ℕ) (points : ℕ → ℂ)
    (initial : MachineState) (row : ℕ) (s : MachineState) : Prop where
  cached : Cached rows n nodes values output arena row s
  completed : ∀ j<row,rowPolynomial s.memory output n j=rowInterpolant n values j points initial.memory
  memoryFrame : ∀ z,(z<output ∨ output+row*(2*n) ≤ z) →
    (z<arena ∨ NLAFFTClientPolynomialInterpolationLayout.endAddress K n arena ≤ z) → s.memory z=initial.memory z
  indexFrame : ∀ i,34700 ≤ i → s.indices i=initial.indices i
  realFrame : ∀ i,32 ≤ i → s.registers i=initial.registers i

theorem cached_transfer (rows n nodes values output arena row : ℕ) (s t : MachineState)
    (h : Cached rows n nodes values output arena row s)
    (hi : ∀ i,34500 ≤ i → t.indices i=s.indices i) : Cached rows n nodes values output arena row t := by
  constructor
  · exact (hi _ (by decide)).trans h.rows_eq
  · exact (hi _ (by decide)).trans h.count_eq
  · exact (hi _ (by decide)).trans h.nodes_eq
  · exact (hi _ (by decide)).trans h.values_eq
  · exact (hi _ (by decide)).trans h.output_eq
  · exact (hi _ (by decide)).trans h.arena_eq
  · exact (hi _ (by decide)).trans h.counter_eq
  · exact (hi _ (by decide)).trans h.values_cursor
  · exact (hi _ (by decide)).trans h.output_cursor
  · exact (hi _ (by decide)).trans h.stride_eq
  · exact (hi _ (by decide)).trans h.zero_eq
  · exact (hi _ (by decide)).trans h.one_eq

theorem invariant_pc (K rows n nodes values output arena row pc : ℕ) (points : ℕ → ℂ)
    (initial s : MachineState) (h : Invariant K rows n nodes values output arena points initial row s) :
    Invariant K rows n nodes values output arena points initial row {s with pc:=pc} := by
  exact ⟨cached_transfer rows n nodes values output arena row s _ h.cached (fun _ _=>rfl),
    h.completed,h.memoryFrame,h.indexFrame,h.realFrame⟩

theorem source_row_before_output (rows n values output row : ℕ) (hr : row<rows)
    (hBefore : values+rows*(2*n) ≤ output) : values+row*(2*n)+2*n ≤ output := by
  have h:=Nat.mul_le_mul_right (2*n) (show row+1 ≤ rows by omega)
  nlinarith only [h,hBefore]

theorem output_row_before_arena (rows n output arena row : ℕ) (hr : row<rows)
    (hBefore : output+rows*(2*n) ≤ arena) : output+row*(2*n)+2*n ≤ arena := by
  have h:=Nat.mul_le_mul_right (2*n) (show row+1 ≤ rows by omega)
  nlinarith only [h,hBefore]

theorem input_prefix (K rows n nodes values output arena row : ℕ) (points : ℕ → ℂ)
    (initial s : MachineState) (h : Invariant K rows n nodes values output arena points initial row s)
    (hBefore : output ≤ arena) : ∀ z,z<output → s.memory z=initial.memory z := by
  intro z hz
  exact h.memoryFrame z (Or.inl hz) (Or.inl (lt_of_lt_of_le hz hBefore))

end NLAFFTClientBatchedNodeInterpolationInvariant
