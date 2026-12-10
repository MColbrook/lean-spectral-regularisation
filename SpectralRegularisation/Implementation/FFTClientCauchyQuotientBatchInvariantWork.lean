module

/- Attributed source port of CauchyQuotientBatchInvariantWork; original pinned source SHA256 832c18b592b627e15e02fc043f4e5c5cc5d76591c5d5464d4a2e5273263fb87c. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.CauchyQuotientBatchProgramWork
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQRemainderFrameWork

@[expose] public section

noncomputable section
namespace NLAFFTClientCauchyQuotientBatchInvariant
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLACauchyQuotientBatchProgram NLAFFTClientPolynomialCoefficientArrayView

def rowValues (memory : ℕ → ℝ) (source n row i : ℕ) : ℂ:=
  NLAPolynomialDegree.readComplex memory source (row*n+i)

def rowQuotient (memory : ℕ → ℝ) (source denominator n row i : ℕ) : ℂ:=
  rowValues memory source n row i / NLAPolynomialDegree.readComplex memory denominator i

structure Cached (rows n denominator source output arena row : ℕ) (s : MachineState) : Prop where
  rows_eq : s.indices 36000=rows
  count_eq : s.indices 36001=n
  denominator_eq : s.indices 36002=denominator
  source_eq : s.indices 36003=source
  output_eq : s.indices 36004=output
  arena_eq : s.indices 36005=arena
  counter_eq : s.indices 36006=row
  source_cursor : s.indices 36007=source+row*(2*n)
  output_cursor : s.indices 36008=output+row*(2*n)
  stride_eq : s.indices 36009=2*n
  zero_eq : s.indices 36099=0
  one_eq : s.indices 36098=1

structure Invariant (rows n denominator source output arena : ℕ)
    (initial : MachineState) (row : ℕ) (s : MachineState) : Prop where
  cached : Cached rows n denominator source output arena row s
  completed : ∀ j<row,∀ i<n,NLAPolynomialDegree.readComplex s.memory output (j*n+i)=
    rowQuotient initial.memory source denominator n j i
  memoryFrame : ∀ z,(z<output ∨ output+row*(2*n) ≤ z) → s.memory z=initial.memory z
  indexFrame : ∀ i,36200 ≤ i → s.indices i=initial.indices i
  realFrame : ∀ i,8 ≤ i → s.registers i=initial.registers i

theorem cached_transfer (rows n denominator source output arena row : ℕ) (s t : MachineState)
    (h : Cached rows n denominator source output arena row s)
    (hi : ∀ i,36000 ≤ i → t.indices i=s.indices i) : Cached rows n denominator source output arena row t := by
  constructor
  · exact (hi _ (by decide)).trans h.rows_eq
  · exact (hi _ (by decide)).trans h.count_eq
  · exact (hi _ (by decide)).trans h.denominator_eq
  · exact (hi _ (by decide)).trans h.source_eq
  · exact (hi _ (by decide)).trans h.output_eq
  · exact (hi _ (by decide)).trans h.arena_eq
  · exact (hi _ (by decide)).trans h.counter_eq
  · exact (hi _ (by decide)).trans h.source_cursor
  · exact (hi _ (by decide)).trans h.output_cursor
  · exact (hi _ (by decide)).trans h.stride_eq
  · exact (hi _ (by decide)).trans h.zero_eq
  · exact (hi _ (by decide)).trans h.one_eq

theorem invariant_pc (rows n denominator source output arena row pc : ℕ)
    (initial s : MachineState) (h : Invariant rows n denominator source output arena initial row s) :
    Invariant rows n denominator source output arena initial row {s with pc:=pc} := by
  exact ⟨cached_transfer rows n denominator source output arena row s _ h.cached (fun _ _=>rfl),
    h.completed,h.memoryFrame,h.indexFrame,h.realFrame⟩

theorem source_row_before_output (rows n source output row : ℕ) (hr : row<rows)
    (hBefore : source+rows*(2*n) ≤ output) : source+row*(2*n)+2*n ≤ output := by
  have h:=Nat.mul_le_mul_right (2*n) (show row+1 ≤ rows by omega)
  nlinarith only [h,hBefore]

theorem output_row_before_arena (rows n output arena row : ℕ) (hr : row<rows)
    (hBefore : output+rows*(2*n) ≤ arena) : output+row*(2*n)+2*n ≤ arena := by
  have h:=Nat.mul_le_mul_right (2*n) (show row+1 ≤ rows by omega)
  nlinarith only [h,hBefore]

theorem input_prefix (rows n denominator source output arena row : ℕ)
    (initial s : MachineState) (h : Invariant rows n denominator source output arena initial row s) :
    ∀ z,z<output → s.memory z=initial.memory z := by
  intro z hz
  exact h.memoryFrame z (Or.inl hz)

end NLAFFTClientCauchyQuotientBatchInvariant
