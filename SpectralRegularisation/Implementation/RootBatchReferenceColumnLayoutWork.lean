module

public import SpectralRegularisation.Implementation.RootBatchReferenceActualDualScalesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLANaturalIndexCode
/-- The low index 1 is the decoded original label. High index 178100
is the dimension. Reserve one output vector for right QR and two for
the gathered row and normalized output of adjoint-left QR. -/
def columnLayout (left : Bool) : List Assignment :=
  [.literal 171235 0,.literal 171236 1,.literal 171237 2,
   .add 129000 178100 171235,.mul 171238 178100 171237,
   if left then .mul 171239 1 178100 else .add 171239 1 171235,
   .mul 171239 171239 171237,
   .add 129001 (if left then 120003 else 120002) 171239,
   .add 129002 31 171235,.add 129003 31 171238,
   .add 129004 (if left then 171236 else 178100) 171235,
   .add 178120 (if left then 129003 else 129002) 171235,
   .add 31 178120 171238]

theorem layout_fields (left : Bool) (a : MachineState) :
    let u:=run (columnLayout left) a
    let n:=a.indices 178100
    let label:=a.indices 1
    u.indices 129000=n ∧ u.indices 129001=(if left then a.indices 120003+2*(label*n) else a.indices 120002+2*label) ∧
    u.indices 129002=a.indices 31 ∧ u.indices 129003=a.indices 31+2*n ∧
    u.indices 129004=(if left then 1 else n) ∧
    u.indices 178120=(if left then a.indices 31+2*n else a.indices 31) ∧
    u.indices 31=u.indices 178120+2*n ∧ u.memory=a.memory ∧ u.registers=a.registers ∧
    (∀ j, j<31 ∨ (31<j ∧ j<129000) ∨ (129004<j ∧ j<171235) ∨ (171239<j ∧ j≠178120) → u.indices j=a.indices j) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals try (cases left <;> simp [columnLayout,run,applyAssignment,destination,value,Nat.mul_comm])
  all_goals
    intro j h
    repeat rw [Function.update_of_ne (by omega)]

def halfScale : Program := [.literal 171240 (1/2) 1,.mul 129001 171207 171240 2,.halt]
def halved (a:MachineState) : MachineState := {a with pc:=2,registers:=Function.update (Function.update a.registers 171240 (1/2)) 129001 (a.registers 171207*(1/2))}
theorem half_scale (a : MachineState) (pc : a.pc=0) :
    execute halfScale 2 a = some (halved a) ∧ Halted halfScale (halved a) ∧
    2*(halved a).registers 129001=a.registers 171207 := by
  refine ⟨?_,rfl,?_⟩
  · simp [execute,step,halfScale,halved,pc]
  · simp [halved];ring
end NLARootBatch.ReferenceTransport
end
