module

public import SpectralRegularisation.Implementation.AdjugateProgramWork

@[expose] public section

noncomputable section
namespace NLAAdjugateCache
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAAdjugateProgram NLAAdjugateLayout

structure StaticCache (k source output : ℕ) (s : MachineState) : Prop where
 order : s.indices 54000=k
 sourceBase : s.indices 54001=source
 outputBase : s.indices 54002=output
 minorOrder : s.indices 54003=k-1
 square : s.indices 54006=k*k
 outputWords : s.indices 54007=2*k*k
 minorPointer : s.indices 54008=minorBase k output
 minorSquare : s.indices 54009=(k-1)*(k-1)
 minorWords : s.indices 54010=2*((k-1)*(k-1))
 determinantPointer : s.indices 54011=determinantBase k output
 endPointer : s.indices 54012=workspaceEnd k output
 zero : s.indices 54098=0
 one : s.indices 54099=1
 two : s.indices 54097=2

theorem setup_static (k source output : ℕ) (s : MachineState)
 (h0 : s.indices 0=k) (h15 : s.indices 15=source) (h16 : s.indices 16=output) :
 StaticCache k source output (run setupAssignments s) := by
 constructor <;> simp [setupAssignments,run,applyAssignment,destination,value,h0,h15,h16,
  minorBase,determinantBase,workspaceEnd,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem setup_position (k source output : ℕ) (s : MachineState)
 (h0 : s.indices 0=k) (h15 : s.indices 15=source) (h16 : s.indices 16=output) :
 let t:=run setupAssignments s
 t.indices 54004=0 ∧ t.indices 54005=0 ∧ t.indices 54013=output := by
 simp [setupAssignments,run,applyAssignment,destination,value,h0,h15,h16]

theorem static_transfer (k source output : ℕ) (s t : MachineState)
 (h : StaticCache k source output s) (hi : ∀ i,54000 ≤ i → t.indices i=s.indices i) :
 StaticCache k source output t := by
 constructor
 · exact (hi _ (by decide)).trans h.order
 · exact (hi _ (by decide)).trans h.sourceBase
 · exact (hi _ (by decide)).trans h.outputBase
 · exact (hi _ (by decide)).trans h.minorOrder
 · exact (hi _ (by decide)).trans h.square
 · exact (hi _ (by decide)).trans h.outputWords
 · exact (hi _ (by decide)).trans h.minorPointer
 · exact (hi _ (by decide)).trans h.minorSquare
 · exact (hi _ (by decide)).trans h.minorWords
 · exact (hi _ (by decide)).trans h.determinantPointer
 · exact (hi _ (by decide)).trans h.endPointer
 · exact (hi _ (by decide)).trans h.zero
 · exact (hi _ (by decide)).trans h.one
 · exact (hi _ (by decide)).trans h.two

theorem minor_ready (k source output row col : ℕ) (s : MachineState)
 (h : StaticCache k source output s) (hrow : s.indices 54004=row) (hcol : s.indices 54005=col) :
 let t:=run minorAssignments s
 t.indices 0=k ∧ t.indices 1=col ∧ t.indices 2=row ∧
 t.indices 15=source ∧ t.indices 16=minorBase k output := by
 simp [minorAssignments,run,applyAssignment,destination,value,h.order,h.sourceBase,
  h.minorPointer,h.zero,hrow,hcol]

theorem determinant_ready (k source output : ℕ) (s : MachineState)
 (h : StaticCache k source output s) :
 let t:=run determinantAssignments s
 t.indices 0=k-1 ∧ t.indices 15=minorBase k output ∧ t.indices 17=determinantBase k output := by
 simp [determinantAssignments,run,applyAssignment,destination,value,h.minorOrder,
  h.minorPointer,h.determinantPointer,h.zero]

theorem maximum_ready (k source output : ℕ) (s : MachineState)
 (h : StaticCache k source output s) :
 let t:=run maximumAssignments s
 t.indices 0=k*k ∧ t.indices 5=output := by
 simp [maximumAssignments,run,applyAssignment,destination,value,h.square,h.outputBase,h.zero]

theorem assignments_high (xs : List Assignment)
 (hx : xs∈[setupAssignments,minorAssignments,determinantAssignments,maximumAssignments,
  divisionAssignments,emptyAssignments,selectedAssignments,returnAssignments])
 (s : MachineState) (i : ℕ) (hi : 54100 ≤ i) : (run xs s).indices i=s.indices i := by
 apply run_index_outside
 intro a ha
 have hd : ∀ a∈xs,destination a<54100 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
   simp [setupAssignments,minorAssignments,determinantAssignments,maximumAssignments,
    divisionAssignments,emptyAssignments,selectedAssignments,returnAssignments,destination]
 have hh:=hd a ha
 omega

end NLAAdjugateCache
end
