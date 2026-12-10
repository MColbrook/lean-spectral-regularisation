module

public import SpectralRegularisation.Implementation.StridedRowCopyProgramWork
public import SpectralRegularisation.Implementation.CoherentRealRegisterFrames1490Dependency

@[expose] public section

noncomputable section
namespace NLAStridedRowCopyData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAStridedRowCopyProgram

structure Cached (rows cols sourceStride destinationStride source output row : ℕ)
    (s : MachineState) : Prop where
  rows_eq : s.indices 13200=rows
  cols_eq : s.indices 13201=cols
  sourceStride_eq : s.indices 13202=sourceStride
  destinationStride_eq : s.indices 13203=destinationStride
  source_eq : s.indices 13204=source
  output_eq : s.indices 13205=output
  zero_eq : s.indices 13209=0
  one_eq : s.indices 13210=1
  two_eq : s.indices 13211=2
  words_eq : s.indices 13212=2*cols
  sourceStep_eq : s.indices 13213=2*sourceStride
  destinationStep_eq : s.indices 13214=2*destinationStride
  sourceSpan_eq : s.indices 13215=rows*(2*sourceStride)
  destinationSpan_eq : s.indices 13216=rows*(2*destinationStride)
  outputEnd_eq : s.indices 13217=output+rows*(2*destinationStride)
  counter_eq : s.indices 13206=row
  sourceCursor_eq : s.indices 13207=source+row*(2*sourceStride)
  outputCursor_eq : s.indices 13208=output+row*(2*destinationStride)

theorem cached_transfer (rows cols sourceStride destinationStride source output row : ℕ)
    (s t : MachineState) (hc : Cached rows cols sourceStride destinationStride source output row s)
    (hi : ∀ i, 13200 ≤ i → t.indices i=s.indices i) :
    Cached rows cols sourceStride destinationStride source output row t := by
  constructor
  · exact (hi 13200 (by omega)).trans hc.rows_eq
  · exact (hi 13201 (by omega)).trans hc.cols_eq
  · exact (hi 13202 (by omega)).trans hc.sourceStride_eq
  · exact (hi 13203 (by omega)).trans hc.destinationStride_eq
  · exact (hi 13204 (by omega)).trans hc.source_eq
  · exact (hi 13205 (by omega)).trans hc.output_eq
  · exact (hi 13209 (by omega)).trans hc.zero_eq
  · exact (hi 13210 (by omega)).trans hc.one_eq
  · exact (hi 13211 (by omega)).trans hc.two_eq
  · exact (hi 13212 (by omega)).trans hc.words_eq
  · exact (hi 13213 (by omega)).trans hc.sourceStep_eq
  · exact (hi 13214 (by omega)).trans hc.destinationStep_eq
  · exact (hi 13215 (by omega)).trans hc.sourceSpan_eq
  · exact (hi 13216 (by omega)).trans hc.destinationSpan_eq
  · exact (hi 13217 (by omega)).trans hc.outputEnd_eq
  · exact (hi 13206 (by omega)).trans hc.counter_eq
  · exact (hi 13207 (by omega)).trans hc.sourceCursor_eq
  · exact (hi 13208 (by omega)).trans hc.outputCursor_eq

def Copied (initial memory : ℕ → ℝ) (sourceStride destinationStride source output done cols : ℕ) : Prop :=
  ∀ row < done, ∀ z < 2*cols,
    memory (output+row*(2*destinationStride)+z)=initial (source+row*(2*sourceStride)+z)

structure Invariant (rows cols sourceStride destinationStride source output : ℕ)
    (initial : MachineState) (done : ℕ) (s : MachineState) : Prop where
  cached : Cached rows cols sourceStride destinationStride source output done s
  copied : Copied initial.memory s.memory sourceStride destinationStride source output done cols
  memoryFrame : ∀ z, z < output ∨ output+rows*(2*destinationStride) ≤ z → s.memory z=initial.memory z
  indexFrame : ∀ i, 13300 ≤ i → s.indices i=initial.indices i
  realFrame : ∀ i, 32 ≤ i → s.registers i=initial.registers i

theorem invariant_pc (rows cols sourceStride destinationStride source output done pc : ℕ)
    (initial s : MachineState) (h : Invariant rows cols sourceStride destinationStride source output initial done s) :
    Invariant rows cols sourceStride destinationStride source output initial done {s with pc:=pc} := by
  exact ⟨cached_transfer rows cols sourceStride destinationStride source output done s _ h.cached (fun _ _ => rfl),
    h.copied,h.memoryFrame,h.indexFrame,h.realFrame⟩

theorem setup_cached (rows cols sourceStride destinationStride source output : ℕ) (s : MachineState)
    (hR : s.indices 0=rows) (hC : s.indices 1=cols)
    (hS : s.indices 2=sourceStride) (hD : s.indices 3=destinationStride)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) :
    Cached rows cols sourceStride destinationStride source output 0 (run setupAssignments s) := by
  constructor <;>
    simp [setupAssignments,run,applyAssignment,destination,value,hR,hC,hS,hD,hSource,hOutput]

theorem advance_cached (rows cols sourceStride destinationStride source output row : ℕ) (s : MachineState)
    (hc : Cached rows cols sourceStride destinationStride source output row s) :
    Cached rows cols sourceStride destinationStride source output (row+1)
      (countedLoopBump (run advanceAssignments s) 13206 13210 (address 1)) := by
  constructor <;>
    simp [advanceAssignments,run,applyAssignment,destination,value,countedLoopBump,
      hc.rows_eq,hc.cols_eq,hc.sourceStride_eq,hc.destinationStride_eq,hc.source_eq,hc.output_eq,
      hc.zero_eq,hc.one_eq,hc.two_eq,hc.words_eq,hc.sourceStep_eq,hc.destinationStep_eq,
      hc.sourceSpan_eq,hc.destinationSpan_eq,hc.outputEnd_eq,hc.counter_eq,
      hc.sourceCursor_eq,hc.outputCursor_eq,Nat.add_mul,Nat.add_assoc]

theorem copy_ready (rows cols sourceStride destinationStride source output row : ℕ) (s : MachineState)
    (hc : Cached rows cols sourceStride destinationStride source output row s) :
    let t:=run copyAssignments {s with pc:=0}
    t.indices 0=2*cols ∧ t.indices 15=source+row*(2*sourceStride) ∧
      t.indices 16=output+row*(2*destinationStride) := by
  simp [copyAssignments,run,applyAssignment,destination,value,
    hc.words_eq,hc.sourceCursor_eq,hc.outputCursor_eq,hc.zero_eq]

theorem return_ready (rows cols sourceStride destinationStride source output row : ℕ) (s : MachineState)
    (hc : Cached rows cols sourceStride destinationStride source output row s) :
    let t:=run returnAssignments {s with pc:=0}
    t.indices 0=rows ∧ t.indices 1=cols ∧ t.indices 15=output ∧
      t.indices 16=output+rows*(2*destinationStride) := by
  simp [returnAssignments,run,applyAssignment,destination,value,
    hc.rows_eq,hc.cols_eq,hc.output_eq,hc.outputEnd_eq,hc.zero_eq]

theorem row_end_le (rows stride cols row : ℕ) (hr : row < rows) (hc : cols ≤ stride) :
    row*(2*stride)+2*cols ≤ rows*(2*stride) := by
  have hm := Nat.mul_le_mul_right stride (show row+1 ≤ rows by omega)
  nlinarith

theorem index_writes : programIndexWritesBelow rowCopyProgram 13300 := by
  unfold programIndexWritesBelow
  decide

theorem real_writes : NLARealRegisterFrames.programRealWritesBelow rowCopyProgram 32 := by
  unfold NLARealRegisterFrames.programRealWritesBelow
  decide

end NLAStridedRowCopyData
