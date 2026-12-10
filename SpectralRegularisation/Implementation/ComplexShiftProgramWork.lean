module

public import SpectralRegularisation

@[expose] public section

/-! Fixed out-of-place additive real jitter of complete complex words.
REAL190 is the unchanged step input. The running multiple is formed by
executed field additions; no square root, logarithm, or conversion is used. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexShiftProgram
open DeterministicSpectralRegularisation

def shiftProgram : Program := [
  .indexLiteral 97003 0 1,.indexLiteral 97004 1 2,.indexLiteral 97005 2 3,
  .indexAdd 97000 97003 97003 4,.indexAdd 97001 96002 97003 5,
  .indexAdd 97002 96003 97003 6,.literal 192 0 7,
  .indexBranchLT 97000 96000 8 19,.read 193 97001 9,
  .indexAdd 97006 97001 97004 10,.read 194 97006 11,
  .add 193 193 192 12,.write 97002 193 13,
  .indexAdd 97007 97002 97004 14,.write 97007 194 15,
  .add 192 192 190 16,.indexAdd 97001 97001 97005 17,
  .indexAdd 97002 97002 97005 18,.indexAdd 97000 97000 97004 7,.halt]

def ready (s : MachineState) : MachineState :=
  let ix:=Function.update s.indices 97003 0
  let ix:=Function.update ix 97004 1
  let ix:=Function.update ix 97005 2
  let ix:=Function.update ix 97000 0
  let ix:=Function.update ix 97001 (s.indices 96002)
  let ix:=Function.update ix 97002 (s.indices 96003)
  {s with
    pc:=7
    indices:=ix
    registers:=Function.update s.registers 192 0}

def bodyResult (s : MachineState) : MachineState :=
  let p:=s.indices 97001
  let q:=s.indices 97002
  let rr:=Function.update s.registers 193 (s.memory p)
  let rr:=Function.update rr 194 (s.memory (p+1))
  let rr:=Function.update rr 193 (s.memory p+s.registers 192)
  let rr:=Function.update rr 192 (s.registers 192+s.registers 190)
  let ix:=Function.update s.indices 97006 (p+1)
  let ix:=Function.update ix 97007 (q+1)
  let ix:=Function.update ix 97001 (p+2)
  let ix:=Function.update ix 97002 (q+2)
  let ix:=Function.update ix 97000 (s.indices 97000+1)
  let mm:=Function.update s.memory q (s.memory p+s.registers 192)
  let mm:=Function.update mm (q+1) (s.memory (p+1))
  {s with
    pc:=7
    indices:=ix
    registers:=rr
    memory:=mm}

theorem shiftProgram_length : shiftProgram.length=20 := rfl

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute shiftProgram 7 s=some (ready s) := by
  simp [execute,step,shiftProgram,ready,hp]

theorem body_execute (s : MachineState) (hp : s.pc=7)
    (hone : s.indices 97004=1) (htwo : s.indices 97005=2)
    (hg : s.indices 97000<s.indices 96000) :
    execute shiftProgram 12 s=some (bodyResult s) := by
  simp [execute,step,shiftProgram,bodyResult,hp,hone,htwo,hg]

theorem finish_execute (s : MachineState) (hp : s.pc=7)
    (hg : ¬s.indices 97000<s.indices 96000) :
    execute shiftProgram 1 s=some {s with pc:=19} := by
  simp [execute,step,shiftProgram,hp,hg]

theorem shift_halted (s : MachineState) (hp : s.pc=19) : Halted shiftProgram s := by
  simp [Halted,shiftProgram,hp]

end NLAComplexShiftProgram
end
