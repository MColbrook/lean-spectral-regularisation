module

public import SpectralRegularisation.Implementation.AdjugateVectorProgramWork

@[expose] public section

noncomputable section
namespace NLAAdjugateVectorCache
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAAdjugateVectorProgram NLAAdjugateVectorLayout NLAAdjugateLayout

structure Cached (k output row col flag : ℕ) (s : MachineState) : Prop where
 order : s.indices 55000=k
 adjugateBase : s.indices 55001=output
 rightPointer : s.indices 55002=rightBase k output
 leftPointer : s.indices 55003=leftBase k output
 endPointer : s.indices 55004=vectorEnd k output
 selectedRow : s.indices 55005=row
 selectedCol : s.indices 55006=col
 flag : s.indices 55007=flag
 vectorWords : s.indices 55008=2*k
 columnPointer : s.indices 55009=columnSource output col
 rowPointer : s.indices 55010=rowSource k output row
 zero : s.indices 55098=0
 one : s.indices 55099=1
 two : s.indices 55097=2

theorem cache_ready (k output row col flag : ℕ) (s : MachineState)
 (h0 : s.indices 0=k) (h15 : s.indices 15=output) (h17 : s.indices 17=workspaceEnd k output)
 (h1 : s.indices 1=row) (h2 : s.indices 2=col) (h3 : s.indices 3=flag) :
 Cached k output row col flag (run cacheAssignments s) := by
 constructor <;> simp [cacheAssignments,run,applyAssignment,destination,value,
  h0,h15,h17,h1,h2,h3,rightBase,leftBase,vectorEnd,columnSource,rowSource,
  Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem cached_transfer (k output row col flag : ℕ) (s t : MachineState)
 (h : Cached k output row col flag s) (hi : ∀ i,55000 ≤ i → t.indices i=s.indices i) :
 Cached k output row col flag t := by
 constructor
 · exact (hi _ (by decide)).trans h.order
 · exact (hi _ (by decide)).trans h.adjugateBase
 · exact (hi _ (by decide)).trans h.rightPointer
 · exact (hi _ (by decide)).trans h.leftPointer
 · exact (hi _ (by decide)).trans h.endPointer
 · exact (hi _ (by decide)).trans h.selectedRow
 · exact (hi _ (by decide)).trans h.selectedCol
 · exact (hi _ (by decide)).trans h.flag
 · exact (hi _ (by decide)).trans h.vectorWords
 · exact (hi _ (by decide)).trans h.columnPointer
 · exact (hi _ (by decide)).trans h.rowPointer
 · exact (hi _ (by decide)).trans h.zero
 · exact (hi _ (by decide)).trans h.one
 · exact (hi _ (by decide)).trans h.two

theorem column_ready (k output row col flag : ℕ) (s : MachineState)
 (h : Cached k output row col flag s) :
 let t:=run columnAssignments s
 t.indices 0=k ∧ t.indices 1=1 ∧ t.indices 2=k ∧ t.indices 3=1 ∧
 t.indices 15=columnSource output col ∧ t.indices 16=rightBase k output := by
 simp [columnAssignments,run,applyAssignment,destination,value,h.order,h.zero,h.columnPointer,h.rightPointer]

theorem row_ready (k output row col flag : ℕ) (s : MachineState)
 (h : Cached k output row col flag s) :
 let t:=run rowAssignments s
 t.indices 0=1 ∧ t.indices 1=k ∧ t.indices 2=k ∧ t.indices 3=k ∧
 t.indices 15=rowSource k output row ∧ t.indices 16=leftBase k output := by
 simp [rowAssignments,run,applyAssignment,destination,value,h.order,h.zero,h.rowPointer,h.leftPointer]

theorem return_ready (k output row col flag : ℕ) (s : MachineState)
 (h : Cached k output row col flag s) :
 let t:=run returnAssignments s
 t.indices 0=k ∧ t.indices 1=row ∧ t.indices 2=col ∧ t.indices 3=flag ∧
 t.indices 15=output ∧ t.indices 16=rightBase k output ∧
 t.indices 17=leftBase k output ∧ t.indices 18=vectorEnd k output := by
 simp [returnAssignments,run,applyAssignment,destination,value,h.order,h.zero,h.selectedRow,
  h.selectedCol,h.flag,h.adjugateBase,h.rightPointer,h.leftPointer,h.endPointer]

theorem assignments_high (xs : List Assignment)
 (hx : xs∈[cacheAssignments,columnAssignments,rowAssignments,returnAssignments])
 (s : MachineState) (i : ℕ) (hi : 55100 ≤ i) : (run xs s).indices i=s.indices i := by
 apply run_index_outside
 intro a ha
 have hd : ∀ a∈xs,destination a<55100 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;>
   simp [cacheAssignments,columnAssignments,rowAssignments,returnAssignments,destination]
 have hh:=hd a ha
 omega

theorem arguments_cached (k output row col flag : ℕ) (xs : List Assignment)
 (hx : xs∈[columnAssignments,rowAssignments,returnAssignments])
 (s : MachineState) (h : Cached k output row col flag s) :
 Cached k output row col flag (run xs s) := by
 apply cached_transfer k output row col flag s _ h
 intro i hi
 apply run_index_outside
 intro a ha
 have hd : ∀ a∈xs,destination a<55000 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> simp [columnAssignments,rowAssignments,returnAssignments,destination]
 have hh:=hd a ha
 omega

end NLAAdjugateVectorCache
end
