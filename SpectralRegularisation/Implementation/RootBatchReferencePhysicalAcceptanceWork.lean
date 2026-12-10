module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellGridWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation

/-- A literal squared-distance test. Equality follows the near branch. -/
def acceptProgram:Program:=[
  .sub 190315 190310 190312 1,.sub 190316 190311 190313 2,
  .mul 190315 190315 190315 3,.mul 190316 190316 190316 4,.add 190317 190315 190316 5,
  .literal 190318 64 6,.mul 190319 190314 190314 7,.mul 190319 190318 190319 8,
  .branchLT 190319 190317 9 10,.indexLiteral 190310 1 11,.indexLiteral 190310 0 11,.halt]

def acceptFinished (s:MachineState) (flag:Bool):MachineState:=
  let x:=s.registers 190310-s.registers 190312
  let y:=s.registers 190311-s.registers 190313
  let sw:=s.registers 190314*s.registers 190314
  let r1:=Function.update (Function.update s.registers 190315 x) 190316 y
  let r2:=Function.update (Function.update r1 190315 (x*x)) 190316 (y*y)
  let r3:=Function.update (Function.update r2 190317 (x*x+y*y)) 190318 64
  { s with
    pc:=11
    indices:=Function.update s.indices 190310 (if flag then 1 else 0)
    registers:=Function.update (Function.update r3 190319 sw) 190319 (64*sw)}

theorem accept_finished (s:MachineState) (pc:s.pc=0):
    let dx:=s.registers 190310-s.registers 190312
    let dy:=s.registers 190311-s.registers 190313
    let w:=s.registers 190314
    let flag:=decide (64*(w*w)<dx*dx+dy*dy)
    execute acceptProgram 10 s=some (acceptFinished s flag) ∧ Halted acceptProgram (acceptFinished s flag):=by
  classical
  intro dx dy w flag
  constructor
  · by_cases b:64*(s.registers 190314*s.registers 190314)<
        (s.registers 190310-s.registers 190312)*(s.registers 190310-s.registers 190312)+
        (s.registers 190311-s.registers 190313)*(s.registers 190311-s.registers 190313) <;>
      simp [execute,step,acceptProgram,pc,acceptFinished,flag,dx,dy,w,b,Function.update_apply]
  · rfl

theorem physical_cell_acceptance (s:MachineState) (pc:s.pc=0) (z a:ℂ) (w:ℝ) (hw:0<w)
    (zr:s.registers 190310=z.re) (zi:s.registers 190311=z.im) (ar:s.registers 190312=a.re)
    (ai:s.registers 190313=a.im) (width:s.registers 190314=w):
    ∃ f,execute acceptProgram 10 s=some f ∧ Halted acceptProgram f ∧
      f.indices 190310=(if 8*w < ‖z-a‖ then 1 else 0) ∧ f.memory=s.memory ∧
      (∀ k,k≠190310 → f.indices k=s.indices k) ∧
      ∀ k,k<190315 ∨ 190319<k → f.registers k=s.registers k:=by
  classical
  have square:‖z-a‖^2=(z.re-a.re)*(z.re-a.re)+(z.im-a.im)*(z.im-a.im):=by
    rw [Complex.sq_norm];rfl
  have eq:64*(w*w)<(z.re-a.re)*(z.re-a.re)+(z.im-a.im)*(z.im-a.im) ↔ 8*w < ‖z-a‖:=by
    rw [←square]
    have nz:=norm_nonneg (z-a)
    constructor <;> intro h <;> nlinarith
  obtain ⟨run,halt⟩:=accept_finished s pc
  refine ⟨_,run,halt,?_,rfl,?_,?_⟩
  · simp [acceptFinished,Function.update_apply,zr,zi,ar,ai,width,eq]
  · intro k out;simp [acceptFinished,Function.update_apply,out]
  · intro k out;simp [acceptFinished,Function.update_apply,show k≠190315 by omega,show k≠190316 by omega,
      show k≠190317 by omega,show k≠190318 by omega,show k≠190319 by omega]
end NLARootBatch.MomentGeometry
end
