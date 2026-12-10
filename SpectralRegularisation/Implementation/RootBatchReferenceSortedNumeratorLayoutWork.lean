module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedSourceViewWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLANaturalIndexCode

def rowWidthPort (left : Bool) : ℕ := if left then 181211 else 181210
def rowSourcePort (left : Bool) : ℕ := if left then 181213 else 181212
/-- Destination 181214 is the next row of the output block. Source row 1 is
the original reference label decoded from the physical sorted record. -/
def numeratorLayout (left : Bool) : List Assignment := [.literal 181215 0,.literal 181216 2,
  .add 0 (rowWidthPort left) 181215,.mul 181217 1 0,.mul 181217 181217 181216,
  .add 15 (rowSourcePort left) 181217,.add 16 181214 181215]

theorem numerator_layout (left : Bool) (a : MachineState) :
    let f:=run (numeratorLayout left) a
    let width:=a.indices (rowWidthPort left)
    f.indices 0=width ∧ f.indices 15=a.indices (rowSourcePort left)+2*(a.indices 1*width) ∧
      f.indices 16=a.indices 181214 ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      (∀ j, 17≤j → j≠181215 → j≠181216 → j≠181217 → f.indices j=a.indices j) := by
  dsimp only
  refine ⟨?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · cases left <;> simp [numeratorLayout,rowWidthPort,run,applyAssignment,destination,value]
  · cases left <;> simp [numeratorLayout,rowWidthPort,rowSourcePort,run,applyAssignment,destination,value,Nat.mul_comm]
  · cases left <;> simp [numeratorLayout,rowWidthPort,run,applyAssignment,destination,value]
  · intro j hj x y z
    cases left <;> simp [numeratorLayout,run,applyAssignment,destination,value,Function.update_apply,
      show j≠0 by omega,show j≠15 by omega,show j≠16 by omega,x,y,z]

def selectNumeratorScale (left : Bool) : Program :=
  if left then [.halt] else [.literal 171207 1 1,.halt]

theorem select_numerator_scale (left : Bool) (a : MachineState) (pc : a.pc=0) :
    ∃ t f, execute (selectNumeratorScale left) t a=some f ∧ Halted (selectNumeratorScale left) f ∧ t≤1 ∧
      f.registers 171207=(if left then a.registers 171207 else 1) ∧ f.indices=a.indices ∧ f.memory=a.memory ∧
      ∀ i, i≠171207 → f.registers i=a.registers i := by
  cases left
  · let f:MachineState:={a with pc:=1,registers:=Function.update a.registers 171207 1}
    exact ⟨1,f,by simp [f,selectNumeratorScale,execute,step,pc],rfl,le_rfl,by simp [f],rfl,rfl,
      fun i hi => Function.update_of_ne hi _ _⟩
  · exact ⟨0,a,rfl,by simp [Halted,selectNumeratorScale,pc],by decide,rfl,rfl,rfl,fun _ _=>rfl⟩
end NLARootBatch.ReferenceTransport
end
