module


public import SpectralRegularisation.Implementation.StridedRowCopyExecutionWork

@[expose] public section

noncomputable section
namespace NLARootAssemblyRowCopyFrame
open DeterministicSpectralRegularisation
open NLAStridedRowCopyProgram NLAStridedRowCopyData NLAStridedRowCopyControl NLAStridedRowCopyCopy

/-- The existing strided row-copy body, including its exact single-row memory frame. The proof follows StridedRowCopyBodyWork and StridedRowCopyControlWork. -/
theorem body_frame (rows cols sourceStride destinationStride source output row : ℕ)
    (initial s : MachineState) (hr : row < rows) (hS : cols ≤ sourceStride) (hD : cols ≤ destinationStride)
    (hSeparate : source+rows*(2*sourceStride) ≤ output ∨ output+rows*(2*destinationStride) ≤ source)
    (hpc : s.pc=address 2) (hInv : Invariant rows cols sourceStride destinationStride source output initial row s) :
    ∃ ticks t, execute rowCopyProgram ticks s=some t ∧ ticks ≤ 12*cols+14 ∧
      rowCopyProgram[t.pc]?=some (.indexAdd 13206 13206 13210 (address 1)) ∧
      t.indices 13206=row ∧ t.indices 13200=rows ∧ t.indices 13210=1 ∧
      (∀ j,j<output+row*(2*destinationStride) ∨ output+row*(2*destinationStride)+2*cols≤j → t.memory j=s.memory j) ∧
      Invariant rows cols sourceStride destinationStride source output initial (row+1)
        (countedLoopBump t 13206 13210 (address 1)) := by
  obtain ⟨tc,copied,hec,hpcopy,htc,hcc,hWords,hCopyMem,hCopyIdx,hCopyReal⟩ :=
    copy_execute rows cols sourceStride destinationStride source output row s hr hS hD hSeparate hpc hInv.cached
  have hSourceEnd := row_end_le rows sourceStride cols row hr hS
  have hDestinationEnd := row_end_le rows destinationStride cols row hr hD
  have hAll : Copied initial.memory copied.memory sourceStride destinationStride source output (row+1) cols := by
    intro j hj z hz
    by_cases hPrev : j < row
    · have hBefore := row_end_le row destinationStride cols j hPrev hD
      have hOutside : output+j*(2*destinationStride)+z < output+row*(2*destinationStride) := by omega
      exact (hCopyMem _ (Or.inl hOutside)).trans (hInv.copied j hPrev z hz)
    · have heq : j=row := by omega
      subst j
      have hSourceOutside : source+row*(2*sourceStride)+z < output ∨
          output+rows*(2*destinationStride) ≤ source+row*(2*sourceStride)+z := by
        rcases hSeparate with h|h
        · left;omega
        · right;omega
      exact (hWords z hz).trans (hInv.memoryFrame _ hSourceOutside)
  obtain ⟨t,hea,hAt,hCounter,hRows,hOne,hCached,hMemory,hReal,hIndex⟩ :=
    advance_execute rows cols sourceStride destinationStride source output row copied hpcopy hcc
  have hExec : execute rowCopyProgram (tc+3) s=some t := by
    rw [execute_add,hec,Option.bind_some]
    exact hea
  refine ⟨tc+3,t,hExec,by omega,hAt,hCounter,hRows,hOne,?_,hCached,?_,?_,?_,?_⟩
  · intro j hj;exact (congrFun hMemory j).trans (hCopyMem j hj)
  · change Copied initial.memory t.memory sourceStride destinationStride source output (row+1) cols
    rw [hMemory]
    exact hAll
  · intro z hz
    change t.memory z=initial.memory z
    rw [hMemory]
    have hOutside : z < output+row*(2*destinationStride) ∨ output+row*(2*destinationStride)+2*cols ≤ z := by
      rcases hz with hz|hz
      · left;omega
      · right;omega
    exact (hCopyMem z hOutside).trans (hInv.memoryFrame z hz)
  · intro i hi
    change (Function.update t.indices 13206 (t.indices 13206+t.indices 13210)) i=initial.indices i
    rw [Function.update_of_ne (by omega : i≠13206)]
    exact (hIndex i hi).trans ((hCopyIdx i hi).trans (hInv.indexFrame i hi))
  · intro i hi
    change t.registers i=initial.registers i
    exact (congrFun hReal i).trans ((hCopyReal i hi).trans (hInv.realFrame i hi))

open NLANaturalIndexCode
theorem setup_frame (rows cols sourceStride destinationStride source output : ℕ) (s : MachineState)
    (hpc : s.pc=0) (hR : s.indices 0=rows) (hC : s.indices 1=cols)
    (hS : s.indices 2=sourceStride) (hD : s.indices 3=destinationStride)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) :
    ∃ t, execute rowCopyProgram 19 s=some t ∧ t.pc=address 1 ∧ t.memory=s.memory ∧
      Invariant rows cols sourceStride destinationStride source output s 0 t := by
  let initial : MachineState := {s with pc:=0}
  let u := run setupAssignments initial
  obtain ⟨he,hh,hp⟩ := program_correct setupAssignments initial rfl
  have hStart : s.pc=address 0 := by simpa [address] using hpc
  have hExec := execute_call 0 1 (program setupAssignments) (by decide) rfl s u hStart setupAssignments.length he hh
  refine ⟨callResult 0 1 u,by simpa [setupAssignments] using hExec,rfl,run_memory setupAssignments initial,?_,?_,?_,
    (execute_frames _ s _ hExec).1,(execute_frames _ s _ hExec).2⟩
  · exact cached_transfer rows cols sourceStride destinationStride source output 0 u _
      (setup_cached rows cols sourceStride destinationStride source output initial hR hC hS hD hSource hOutput)
      (fun _ _ => rfl)
  · intro row hr
    omega
  · intro z hz
    exact congrFun (run_memory setupAssignments initial) z


end NLARootAssemblyRowCopyFrame
