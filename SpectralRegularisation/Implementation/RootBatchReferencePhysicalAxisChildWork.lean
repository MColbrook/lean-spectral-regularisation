module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellRoutingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation

/-- One literal midpoint comparison on one axis. Real register 190300
holds the source coordinate, 190301 the old centre, 190302 the width.
Integer register 190300 holds the old key. -/
def axisStepProgram:Program:=[
  .literal 190303 (1/4) 1,.mul 190304 190302 190303 2,.indexAdd 190300 190300 190300 3,
  .branchLT 190300 190301 4 6,.sub 190301 190301 190304 5,.indexLiteral 190301 0 8,
  .add 190301 190301 190304 7,.indexLiteral 190301 1 8,
  .indexAdd 190300 190300 190301 9,.add 190302 190304 190304 10,.halt]

def axisFinished (s:MachineState) (lower:Bool):MachineState:=
  let q:=s.registers 190302*(1/4)
  let mid:=if lower then s.registers 190301-q else s.registers 190301+q
  let digit:ℕ:=if lower then 0 else 1
  { s with
    pc:=10
    registers:=Function.update (Function.update (Function.update (Function.update s.registers 190303 (1/4)) 190304 q) 190301 mid) 190302 (q+q)
    indices:=Function.update (Function.update (Function.update s.indices 190300 (s.indices 190300+s.indices 190300)) 190301 digit)
      190300 (s.indices 190300+s.indices 190300+digit)}

theorem execute_axis_step (s:MachineState) (pc:s.pc=0):
    let lower:=decide (s.registers 190300<s.registers 190301)
    execute axisStepProgram 8 s=some (axisFinished s lower) ∧ Halted axisStepProgram (axisFinished s lower):=by
  classical
  intro lower
  constructor
  · by_cases b:s.registers 190300<s.registers 190301 <;>
      simp [execute,step,axisStepProgram,pc,b,lower,axisFinished,Function.update_apply]
  · rfl

theorem actual_axis_child (s:MachineState) (pc:s.pc=0) (x w:ℝ) (hw:0<w)
    (value:s.registers 190300=x) (width:s.registers 190302=w)
    (center:s.registers 190301=axisCenter w (axisKey w x))
    (key:(s.indices 190300:ℤ)=axisKey w x):
    ∃ f,execute axisStepProgram 8 s=some f ∧ Halted axisStepProgram f ∧
      (f.indices 190300:ℤ)=axisKey (w/2) x ∧ f.registers 190301=axisCenter (w/2) (axisKey (w/2) x) ∧
      f.registers 190302=w/2 ∧ f.registers 190300=x ∧ f.memory=s.memory ∧
      (∀ k,k≠190300 → k≠190301 → f.indices k=s.indices k) ∧
      ∀ k,k<190301 ∨ 190304<k → f.registers k=s.registers k:=by
  classical
  let lower:=decide (s.registers 190300<s.registers 190301)
  obtain ⟨ex,halt⟩:=execute_axis_step s pc
  refine ⟨axisFinished s lower,ex,halt,?_,?_,?_,?_,rfl,?_,?_⟩
  · rw [axis_next w x hw]
    by_cases b:x<axisCenter w (axisKey w x) <;> simp [axisFinished,lower,value,center,b,Function.update_apply,key] <;> ring
  · rw [axis_next w x hw]
    by_cases b:x<axisCenter w (axisKey w x) <;>
      simp [axisFinished,lower,value,center,width,b,Function.update_apply] <;> simp [axisCenter] <;> ring
  · simp [axisFinished,Function.update_apply,width];ring
  · simpa [axisFinished,Function.update_apply] using value
  · intro k one two;simp [axisFinished,Function.update_apply,one,two]
  · intro k out
    simp [axisFinished,Function.update_apply,show k≠190301 by omega,show k≠190302 by omega,show k≠190303 by omega,show k≠190304 by omega]
end NLARootBatch.MomentGeometry
end
