module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowZeroWork
public import SpectralRegularisation.Implementation.BatchedPolynomialWindowBoundsWork
public import SpectralRegularisation.Implementation.BatchedPolynomialWindowSelectionWork
public import SpectralRegularisation.Implementation.BatchedPolynomialWindowMemoryWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialWindowCell
open DeterministicSpectralRegularisation
open NLABatchedPolynomialWindowProgram NLABatchedPolynomialWindowData
open NLABatchedPolynomialWindowZero NLABatchedPolynomialWindowBounds
open NLABatchedPolynomialWindowSelection NLABatchedPolynomialWindowMemory
open NLABatchedPolynomialWindowFrames

theorem cell_execute (L : Layout) (done row col : ℕ) (s : MachineState)
    (hpc : s.pc=address 2) (hc : Cached L done row col s)
    (hBefore : L.source+2*(L.sourceRows*L.rowStride+L.sourceCols*L.colStride+L.sourceCount) ≤ L.output)
    (hShift : L.shift+L.sourceCount ≤ L.outCount) :
    ∃ ticks t, execute panelProgram ticks s=some t ∧ t.pc=address 11 ∧
      ticks ≤ 8*L.outCount+12*L.sourceCount+26 ∧ Cached L done row col t ∧
      (∀ z < 2*L.outCount, t.memory (outputCursor L done+z)=expectedWord L s.memory row col z) ∧
      (∀ z, z < outputCursor L done ∨ outputCursor L done+2*L.outCount ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 12800 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨tz,zeroed,hez,hpz,htz,hcz,hZero,hZeroFrame,_,_⟩ := zero_execute L done row col s hpc hc
  obtain ⟨tb,bounded,heb,htb,hpb,hcb,hm,hr,hi⟩ := bounds_execute L done row col zeroed hpz hcz
  by_cases hValid : L.rowStart+row < L.sourceRows ∧ L.colStart+col < L.sourceCols
  · have hpReady : bounded.pc=address 6 := by simpa [hValid] using hpb
    have hSourceBefore := source_prefix_before L done row col hBefore hValid.1 hValid.2
    obtain ⟨tc,t,hec,hpt,htc,hct,hWords,hMem,_,_⟩ := prepared_copy_execute L done row col bounded hpReady hcb (by omega)
    have hExec : execute panelProgram (tz+tb+tc) s=some t := by
      rw [execute_add,execute_add,hez,Option.bind_some,heb,Option.bind_some]
      exact hec
    have hBoundedZero : ∀ z < 2*L.outCount, bounded.memory (outputCursor L done+z)=0 := by
      intro z hz
      exact (congrFun hm _).trans (hZero z hz)
    have hSource : ∀ z < 2*available L row,
        bounded.memory (sourceCursor L row col+z)=s.memory (sourceCursor L row col+z) := by
      intro z hz
      exact (congrFun hm _).trans (hZeroFrame _ (Or.inl (by omega)))
    refine ⟨tz+tb+tc,t,hExec,hpt,by omega,hct,?_,?_,
      (execute_frames _ s _ hExec).1,(execute_frames _ s _ hExec).2⟩
    · exact copied_cell L s.memory bounded.memory bounded.memory t.memory done row col
        hValid.1 hValid.2 hBoundedZero hSource hWords hMem
    · intro z hz
      have hq : available L row ≤ L.sourceCount := Nat.min_le_left _ _
      have hOutside : z < outputCursor L done+2*L.shift ∨
          outputCursor L done+2*L.shift+2*available L row ≤ z := by omega
      exact (hMem z hOutside).trans ((congrFun hm z).trans (hZeroFrame z hz))
  · have hpEnd : bounded.pc=address 11 := by simpa [hValid] using hpb
    have hExec : execute panelProgram (tz+tb) s=some bounded := by
      rw [execute_add,hez,Option.bind_some]
      exact heb
    refine ⟨tz+tb,bounded,hExec,hpEnd,by omega,hcb,?_,?_,
      (execute_frames _ s _ hExec).1,(execute_frames _ s _ hExec).2⟩
    · apply zero_cell L s.memory bounded.memory done row col hValid
      intro z hz
      exact (congrFun hm _).trans (hZero z hz)
    · intro z hz
      exact (congrFun hm z).trans (hZeroFrame z hz)

end NLABatchedPolynomialWindowCell
