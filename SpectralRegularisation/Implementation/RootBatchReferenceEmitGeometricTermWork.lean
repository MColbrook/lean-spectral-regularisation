module

public import SpectralRegularisation.Implementation.RootBatchReferenceHeapProbeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.GroupDriver NLANaturalIndexCode

/-- Emit the current complex coefficient and multiply it by the fixed
complex ratio. One loop serves both source and target Taylor factors. -/
def emitGeometricTerm:Program:=[
  .indexAdd 190406 181220 181220 1,.indexAdd 190406 190405 190406 2,.write 190406 190401 3,
  .indexAdd 190406 190406 183048 4,.write 190406 190402 5,.mul 190407 190401 190403 6,
  .mul 190408 190402 190404 7,.sub 190407 190407 190408 8,.mul 190408 190401 190404 9,
  .mul 190409 190402 190403 10,.add 190402 190408 190409 11,.copy 190401 190407 12,.halt]

def termAt (s:MachineState):ℂ:=⟨s.registers 190401,s.registers 190402⟩
def ratioAt (s:MachineState):ℂ:=⟨s.registers 190403,s.registers 190404⟩
def emittedGeometricTerm (a:MachineState):MachineState:=
  let h:=a.indices 181220+a.indices 181220
  let y:=a.indices 190405+h
  let one:=a.indices 183048
  let c:=termAt a
  let u:=ratioAt a
  let ii:=Function.update (Function.update (Function.update a.indices 190406 h) 190406 y) 190406 (y+one)
  let mm:=Function.update (Function.update a.memory y c.re) (y+one) c.im
  let rr:=Function.update (Function.update a.registers 190407 (c.re*u.re)) 190408 (c.im*u.im)
  let tt:=Function.update (Function.update (Function.update rr 190407 (c.re*u.re-c.im*u.im)) 190408 (c.re*u.im)) 190409 (c.im*u.re)
  { a with
    pc:=12
    indices:=ii
    memory:=mm
    registers:=Function.update (Function.update tt 190402 (c.re*u.im+c.im*u.re)) 190401 (c.re*u.re-c.im*u.im) }

theorem emit_geometric_term (s:MachineState) (pc:s.pc=0) (one:s.indices 183048=1):
    let base:=s.indices 190405+2*s.indices 181220
    ∃ f,execute emitGeometricTerm 12 s=some f ∧ Halted emitGeometricTerm f ∧
      NLAPolynomialDegree.readComplex f.memory base 0=termAt s ∧ termAt f=termAt s*ratioAt s ∧
      (∀ x,x<base ∨ base+2≤x → f.memory x=s.memory x) ∧
      (∀ i,i≠190406 → f.indices i=s.indices i) ∧
      ∀ i,i∉[190401,190402,190407,190408,190409] → f.registers i=s.registers i:=by
  intro base
  refine ⟨emittedGeometricTerm s,?_,rfl,?_,?_,?_,?_,?_⟩
  · simp (config:={maxSteps:=1200000}) [execute,step,emitGeometricTerm,emittedGeometricTerm,pc,termAt,ratioAt,Function.update_apply]
  · have eq:s.indices 190405+(s.indices 181220+s.indices 181220)=base:=by dsimp [base];omega
    apply Complex.ext <;> simp [emittedGeometricTerm,NLAPolynomialDegree.readComplex,eq,one,Function.update_apply]
  · apply Complex.ext <;> simp [termAt,ratioAt,emittedGeometricTerm,Complex.mul_re,Complex.mul_im] <;> ring
  · intro x out
    have e0:x≠s.indices 190405+(s.indices 181220+s.indices 181220):=by dsimp [base] at out;omega
    have e1:x≠s.indices 190405+(s.indices 181220+s.indices 181220)+s.indices 183048:=by dsimp [base] at out;omega
    simp [emittedGeometricTerm,Function.update_apply,e0,e1]
  · intro i h;simp [emittedGeometricTerm,Function.update_apply,h]
  · intro i h;simp at h;simp [emittedGeometricTerm,Function.update_apply,h]
end NLARootBatch.MomentGeometry
end
