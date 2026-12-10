module

/- Attributed source port of BatchedCoreHalfSwapDataWork; original pinned source SHA256 c6ad4221463395dcbe78a1ff434c6d83b2b3e05e83908cc6ef4fece417bc48f9. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreHalfSwapProgramWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreHalfSwapData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreHalfSwapProgram

structure Cached (E h source output row : ℕ) (s : MachineState) : Prop where
  entries : s.indices 12300=E
  half : s.indices 12301=h
  sourceCursor : s.indices 12302=source+4*h*row
  outputCursor : s.indices 12303=output+4*h*row
  counter : s.indices 12304=row
  zero : s.indices 12305=0
  one : s.indices 12306=1
  halfWords : s.indices 12307=2*h
  stride : s.indices 12308=4*h

theorem setup_cached (E h source output : ℕ) (s : MachineState)
    (hE : s.indices 0=E) (hh : s.indices 1=h)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) :
    Cached E h source output 0 (run setupAssignments s) := by
  constructor <;>
    simp [setupAssignments,run,applyAssignment,destination,value,hE,hh,hSource,hOutput]
  all_goals omega

theorem cached_transfer (E h source output row : ℕ) (s t : MachineState)
    (hc : Cached E h source output row s)
    (hi : ∀ i, 12300 ≤ i → t.indices i=s.indices i) : Cached E h source output row t := by
  rcases hc with ⟨hE,hh,hs,ho,hr,h0,h1,h2,h4⟩
  constructor <;> first | exact (hi _ (by omega)).trans (by assumption)

theorem cached_pc (E h source output row pc : ℕ) (s : MachineState)
    (hc : Cached E h source output row s) : Cached E h source output row {s with pc:=pc} := by
  rcases hc with ⟨hE,hh,hs,ho,hr,h0,h1,h2,h4⟩
  exact ⟨hE,hh,hs,ho,hr,h0,h1,h2,h4⟩

theorem advance_cached (E h source output row : ℕ) (s : MachineState)
    (hc : Cached E h source output row s) :
    Cached E h source output (row+1)
      (countedLoopBump (run advanceAssignments s) 12304 12306 (address 1)) := by
  constructor <;>
    simp [advanceAssignments,run,applyAssignment,destination,value,countedLoopBump,
      hc.entries,hc.half,hc.sourceCursor,hc.outputCursor,hc.counter,
      hc.zero,hc.one,hc.halfWords,hc.stride]
  all_goals ring

def Swapped (memory initial : ℕ → ℝ) (source output completed h : ℕ) : Prop :=
  ∀ row<completed, ∀ z<2*h,
    memory (output+4*h*row+z)=initial (source+4*h*row+2*h+z) ∧
    memory (output+4*h*row+2*h+z)=initial (source+4*h*row+z)

structure Invariant (E h source output : ℕ) (initial : MachineState)
    (row : ℕ) (s : MachineState) : Prop where
  cached : Cached E h source output row s
  swapped : Swapped s.memory initial.memory source output row h
  memoryFrame : ∀ z, z<output ∨ output+4*h*E ≤ z → s.memory z=initial.memory z
  indexFrame : ∀ i, 12400 ≤ i → s.indices i=initial.indices i
  realFrame : ∀ i, 32 ≤ i → s.registers i=initial.registers i

theorem invariant_pc (E h source output row pc : ℕ) (initial s : MachineState)
    (hi : Invariant E h source output initial row s) :
    Invariant E h source output initial row {s with pc:=pc} := by
  exact ⟨cached_pc E h source output row pc s hi.cached,
    hi.swapped,hi.memoryFrame,hi.indexFrame,hi.realFrame⟩

end NLAFFTClientBatchedCoreHalfSwapData
