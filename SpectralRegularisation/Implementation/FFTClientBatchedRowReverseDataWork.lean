module

/- Attributed source port of BatchedRowReverseDataWork; original pinned source SHA256 2516436374f71b8356c90117fa8ed186dae72bd1b7b7890091f9510eda340aff. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.BatchedRowReverseProgramWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreHalfSwapCoefficientWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialCoefficientArrayViewWork
public import SpectralRegularisation.Implementation.CoherentRealRegisterFrames1490Dependency

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedRowReverseData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABatchedRowReverseProgram
open NLAFFTClientBatchedCoreHalfSwapCoefficient NLAFFTClientPolynomialCoefficientArrayView

structure Cached (rows count source output row : ℕ) (s : MachineState) : Prop where
  rows_eq : s.indices 28140=rows
  count_eq : s.indices 28141=count
  source_eq : s.indices 28142=source
  output_eq : s.indices 28143=output
  zero_eq : s.indices 28150=0
  one_eq : s.indices 28151=1
  two_eq : s.indices 28152=2
  step_eq : s.indices 28153=2*count
  span_eq : s.indices 28154=rows*(2*count)
  outputEnd_eq : s.indices 28155=output+rows*(2*count)
  counter_eq : s.indices 28144=row
  sourceCursor_eq : s.indices 28145=source+row*(2*count)
  outputCursor_eq : s.indices 28146=output+row*(2*count)

theorem cached_transfer (rows count source output row : ℕ) (s t : MachineState)
    (hc : Cached rows count source output row s)
    (hi : ∀ i,28140 ≤ i → t.indices i=s.indices i) : Cached rows count source output row t := by
  constructor
  · exact (hi 28140 (by decide)).trans hc.rows_eq
  · exact (hi 28141 (by decide)).trans hc.count_eq
  · exact (hi 28142 (by decide)).trans hc.source_eq
  · exact (hi 28143 (by decide)).trans hc.output_eq
  · exact (hi 28150 (by decide)).trans hc.zero_eq
  · exact (hi 28151 (by decide)).trans hc.one_eq
  · exact (hi 28152 (by decide)).trans hc.two_eq
  · exact (hi 28153 (by decide)).trans hc.step_eq
  · exact (hi 28154 (by decide)).trans hc.span_eq
  · exact (hi 28155 (by decide)).trans hc.outputEnd_eq
  · exact (hi 28144 (by decide)).trans hc.counter_eq
  · exact (hi 28145 (by decide)).trans hc.sourceCursor_eq
  · exact (hi 28146 (by decide)).trans hc.outputCursor_eq

def Reversed (initial memory : ℕ → ℝ) (source output done count : ℕ) : Prop :=
  Rows memory output done count (fun row=>(rowPolynomial initial source count row).reflect (count-1))

structure Invariant (rows count source output : ℕ) (initial : MachineState)
    (done : ℕ) (s : MachineState) : Prop where
  cached : Cached rows count source output done s
  reversed : Reversed initial.memory s.memory source output done count
  memoryFrame : ∀ z,z<output ∨ output+rows*(2*count) ≤ z → s.memory z=initial.memory z
  indexFrame : ∀ i,28160 ≤ i → s.indices i=initial.indices i
  realFrame : ∀ i,32 ≤ i → s.registers i=initial.registers i

theorem invariant_pc (rows count source output done pc : ℕ) (initial s : MachineState)
    (h : Invariant rows count source output initial done s) :
    Invariant rows count source output initial done {s with pc:=pc} := by
  exact ⟨cached_transfer rows count source output done s _ h.cached (fun _ _=>rfl),
    h.reversed,h.memoryFrame,h.indexFrame,h.realFrame⟩

theorem setup_cached (rows count source output : ℕ) (s : MachineState)
    (hRows : s.indices 0=rows) (hCount : s.indices 1=count)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) :
    Cached rows count source output 0 (run setupAssignments s) := by
  constructor <;> simp [setupAssignments,run,applyAssignment,destination,value,
    hRows,hCount,hSource,hOutput]

theorem advance_cached (rows count source output row : ℕ) (s : MachineState)
    (hc : Cached rows count source output row s) :
    Cached rows count source output (row+1)
      (countedLoopBump (run advanceAssignments s) 28144 28151 (address 1)) := by
  constructor <;> simp [advanceAssignments,run,applyAssignment,destination,value,countedLoopBump,
    hc.rows_eq,hc.count_eq,hc.source_eq,hc.output_eq,hc.zero_eq,hc.one_eq,hc.two_eq,
    hc.step_eq,hc.span_eq,hc.outputEnd_eq,hc.counter_eq,hc.sourceCursor_eq,hc.outputCursor_eq,
    Nat.add_mul,Nat.add_assoc]

theorem reverse_ready (rows count source output row : ℕ) (s : MachineState)
    (hc : Cached rows count source output row s) :
    let t:=run copyAssignments {s with pc:=0}
    t.indices 0=count ∧ t.indices 15=source+row*(2*count) ∧
      t.indices 16=output+row*(2*count) := by
  simp [copyAssignments,run,applyAssignment,destination,value,
    hc.count_eq,hc.sourceCursor_eq,hc.outputCursor_eq,hc.zero_eq]

theorem return_ready (rows count source output row : ℕ) (s : MachineState)
    (hc : Cached rows count source output row s) :
    let t:=run returnAssignments {s with pc:=0}
    t.indices 0=rows ∧ t.indices 1=count ∧ t.indices 15=output ∧
      t.indices 16=output+rows*(2*count) := by
  simp [returnAssignments,run,applyAssignment,destination,value,
    hc.rows_eq,hc.count_eq,hc.output_eq,hc.outputEnd_eq,hc.zero_eq]

theorem row_end_le (rows count row : ℕ) (hr : row<rows) :
    row*(2*count)+2*count ≤ rows*(2*count) := by
  have h:=Nat.mul_le_mul_right (2*count) (show row+1 ≤ rows by omega)
  simpa only [Nat.add_mul,Nat.one_mul] using h

theorem index_writes : programIndexWritesBelow rowReverseProgram 28160 := by
  unfold programIndexWritesBelow
  decide

theorem real_writes : NLARealRegisterFrames.programRealWritesBelow rowReverseProgram 32 := by
  unfold NLARealRegisterFrames.programRealWritesBelow
  decide

end NLAFFTClientBatchedRowReverseData
