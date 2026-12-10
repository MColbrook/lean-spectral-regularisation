module

public import SpectralRegularisation.Implementation.RootBatchReferenceActualDualScalesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAPolynomialDegree

/-- The eigenvalue is loaded through the decoded original label in index 1.
Right QR uses the ordinary pole. Adjoint-left QR uses its conjugate. -/
def poleProgram (left : Bool) : Program := [
  .indexAdd 171221 1 1 1,.indexAdd 171221 120004 171221 2,
  .read 171226 171221 3,.indexLiteral 171222 1 4,
  .indexAdd 171221 171221 171222 5,.read 171227 171221 6,
  .literal 171228 0 7,if left then .sub 171227 171228 171227 8 else .copy 171227 171227 8,.halt]

def poleState (left : Bool) (a : MachineState) : MachineState :=
  let addr := a.indices 120004+2*a.indices 1
  let r := a.memory addr
  let im := a.memory (addr+1)
  {a with
    pc:=8
    indices:=Function.update (Function.update a.indices 171222 1) 171221 (addr+1)
    registers:=Function.update (Function.update (Function.update a.registers 171226 r) 171228 0) 171227 (if left then -im else im)}

theorem pole_executes (left : Bool) (a : MachineState) (pc : a.pc=0) :
    execute (poleProgram left) 8 a=some (poleState left a) ∧ Halted (poleProgram left) (poleState left a) := by
  cases left <;> constructor
  all_goals try rfl
  all_goals
    simp [execute,step,poleProgram,poleState,pc,Function.update_apply,two_mul]
    constructor <;> funext i
    all_goals
      by_cases h1 : i=171221 <;> by_cases h2 : i=171222 <;>
        by_cases h3 : i=171226 <;> by_cases h4 : i=171227 <;> by_cases h5 : i=171228 <;>
        simp [h1,h2,h3,h4,h5,Function.update_apply]

theorem pole_value (left : Bool) (a : MachineState) :
    (⟨(poleState left a).registers 171226,(poleState left a).registers 171227⟩:ℂ)=
      if left then star (NLAPolynomialDegree.readComplex a.memory (a.indices 120004) (a.indices 1))
      else NLAPolynomialDegree.readComplex a.memory (a.indices 120004) (a.indices 1) := by
  cases left <;> apply Complex.ext <;> simp [poleState,NLAPolynomialDegree.readComplex]

end NLARootBatch.ReferenceTransport
end
