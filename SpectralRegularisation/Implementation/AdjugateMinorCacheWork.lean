module

public import SpectralRegularisation.Implementation.AdjugateMinorProgramWork
public import SpectralRegularisation.Implementation.AdjugateMinorAlgebraWork

@[expose] public section

noncomputable section
namespace NLAAdjugateMinorCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAAdjugateMinorProgram NLAAdjugateMinorAlgebra

structure Cached (k source output deletedRow deletedCol row : ℕ) (s : MachineState) : Prop where
 order : s.indices 52000=k
 minorOrder : s.indices 52001=k-1
 sourceBase : s.indices 52002=source
 outputBase : s.indices 52003=output
 deletedRow : s.indices 52004=deletedRow
 deletedCol : s.indices 52005=deletedCol
 counter : s.indices 52006=row
 zero : s.indices 52098=0
 one : s.indices 52099=1
 two : s.indices 52097=2

theorem setup_cached (k source output deletedRow deletedCol : ℕ) (s : MachineState)
 (h0 : s.indices 0=k) (h1 : s.indices 1=deletedRow) (h2 : s.indices 2=deletedCol)
 (h15 : s.indices 15=source) (h16 : s.indices 16=output) :
 Cached k source output deletedRow deletedCol 0 (run setupAssignments s) := by
 constructor <;> simp [setupAssignments,run,applyAssignment,destination,value,h0,h1,h2,h15,h16]

theorem cached_transfer (k source output deletedRow deletedCol row : ℕ) (s t : MachineState)
 (h : Cached k source output deletedRow deletedCol row s)
 (hi : ∀ i,52000 ≤ i → t.indices i=s.indices i) :
 Cached k source output deletedRow deletedCol row t := by
 constructor
 · exact (hi _ (by decide)).trans h.order
 · exact (hi _ (by decide)).trans h.minorOrder
 · exact (hi _ (by decide)).trans h.sourceBase
 · exact (hi _ (by decide)).trans h.outputBase
 · exact (hi _ (by decide)).trans h.deletedRow
 · exact (hi _ (by decide)).trans h.deletedCol
 · exact (hi _ (by decide)).trans h.counter
 · exact (hi _ (by decide)).trans h.zero
 · exact (hi _ (by decide)).trans h.one
 · exact (hi _ (by decide)).trans h.two

theorem prefix_ready (k source output deletedRow deletedCol row : ℕ) (s : MachineState)
 (h : Cached k source output deletedRow deletedCol row s)
 (hm : s.indices 52007=skipIndex deletedRow row) :
 let t:=run prefixAssignments s
 t.indices 0=2*deletedCol ∧
 t.indices 15=source+2*(skipIndex deletedRow row*k) ∧
 t.indices 16=output+2*(row*(k-1)) ∧
 t.indices 52008=source+2*(skipIndex deletedRow row*k) ∧
 t.indices 52009=output+2*(row*(k-1)) := by
 simp [prefixAssignments,run,applyAssignment,destination,value,h.order,h.minorOrder,
  h.sourceBase,h.outputBase,h.deletedCol,h.counter,h.two,h.zero,hm,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem suffix_ready (k source output deletedRow deletedCol row : ℕ) (s : MachineState)
 (h : Cached k source output deletedRow deletedCol row s)
 (hs : s.indices 52008=source+2*(skipIndex deletedRow row*k))
 (ho : s.indices 52009=output+2*(row*(k-1))) :
 let t:=run suffixAssignments s
 t.indices 0=2*(k-1-deletedCol) ∧
 t.indices 15=source+2*(skipIndex deletedRow row*k)+2*(deletedCol+1) ∧
 t.indices 16=output+2*(row*(k-1))+2*deletedCol := by
 simp [suffixAssignments,run,applyAssignment,destination,value,h.minorOrder,h.deletedCol,
  h.two,hs,ho,Nat.mul_comm,Nat.add_mul,Nat.add_assoc]

theorem return_ready (k source output deletedRow deletedCol row : ℕ) (s : MachineState)
 (h : Cached k source output deletedRow deletedCol row s) :
 let t:=run returnAssignments s
 t.indices 0=k-1 ∧ t.indices 15=output ∧ t.indices 16=output+2*((k-1)*(k-1)) := by
 simp [returnAssignments,run,applyAssignment,destination,value,h.minorOrder,h.outputBase,
  h.two,h.zero,Nat.mul_comm]

theorem assignments_high (xs : List Assignment)
 (hx : xs=setupAssignments ∨ xs=prefixAssignments ∨ xs=suffixAssignments ∨ xs=returnAssignments)
 (s : MachineState) (i : ℕ) (hi : 52100 ≤ i) : (run xs s).indices i=s.indices i := by
 apply run_index_outside
 intro a ha
 have hd : ∀ a∈xs,destination a<52100 := by
  rcases hx with rfl|rfl|rfl|rfl <;>
   simp [setupAssignments,prefixAssignments,suffixAssignments,returnAssignments,destination]
 have hh:=hd a ha
 omega

end NLAAdjugateMinorCache
end
