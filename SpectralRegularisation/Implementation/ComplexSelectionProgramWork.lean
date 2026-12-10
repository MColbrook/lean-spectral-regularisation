module

public import SpectralRegularisation

@[expose] public section

/-! Fixed in-place selection sorter of complex pairs by real part.
The input count at96000 and buffer at96002 are ordinary natural registers.
Every read, comparison, complete-pair swap, and loop update is charged. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexSelectionProgram
open DeterministicSpectralRegularisation

def sortProgram : Program := [
  .indexLiteral 97190 0 1,.indexLiteral 97191 1 2,.indexLiteral 97192 2 3,
  .indexLiteral 97100 0 4,.indexBranchLT 97100 96000 5 31,
  .indexAdd 97102 97100 97190 6,.indexAdd 97101 97100 97191 7,
  .indexMul 97103 97192 97100 8,.indexAdd 97103 96002 97103 9,
  .read 180 97103 10,.indexBranchLT 97101 96000 11 18,
  .indexMul 97104 97192 97101 12,.indexAdd 97104 96002 97104 13,
  .read 181 97104 14,.branchLT 181 180 15 17,.copy 180 181 16,
  .indexAdd 97102 97101 97190 17,.indexAdd 97101 97101 97191 10,
  .indexMul 97105 97192 97102 19,.indexAdd 97105 96002 97105 20,
  .indexAdd 97106 97103 97191 21,.read 182 97103 22,
  .read 183 97106 23,.indexAdd 97107 97105 97191 24,
  .read 184 97105 25,.read 185 97107 26,.write 97103 184 27,
  .write 97106 185 28,.write 97105 182 29,.write 97107 183 30,
  .indexAdd 97100 97100 97191 4,.halt]

def ready (s : MachineState) : MachineState :=
  {s with
    pc:=4
    indices:=Function.update (Function.update (Function.update
      (Function.update s.indices 97190 0) 97191 1) 97192 2) 97100 0}

def prepared (s : MachineState) : MachineState :=
  let i:=s.indices 97100
  let p:=s.indices 96002+2*i
  let ix:=Function.update s.indices 97102 i
  let ix:=Function.update ix 97101 (i+1)
  let ix:=Function.update ix 97103 p
  {s with
    pc:=10
    indices:=ix
    registers:=Function.update s.registers 180 (s.memory p)}

def candidate (s : MachineState) : ℝ :=
  s.memory (s.indices 96002+2*s.indices 97101)

def scanCost (s : MachineState) : ℕ :=
  if candidate s<s.registers 180 then 8 else 6

def scanBody (s : MachineState) : MachineState :=
  let p:=s.indices 96002+2*s.indices 97101
  let ix:=Function.update s.indices 97104 p
  let ix:=if candidate s<s.registers 180 then Function.update ix 97102 (s.indices 97101) else ix
  let rr:=Function.update s.registers 181 (candidate s)
  let rr:=if candidate s<s.registers 180 then Function.update rr 180 (candidate s) else rr
  {s with
    pc:=10
    indices:=Function.update ix 97101 (s.indices 97101+1)
    registers:=rr}

def swapped (s : MachineState) : MachineState :=
  let p:=s.indices 97103
  let q:=s.indices 96002+2*s.indices 97102
  let ix:=Function.update s.indices 97105 q
  let ix:=Function.update ix 97106 (p+1)
  let ix:=Function.update ix 97107 (q+1)
  let rr:=Function.update s.registers 182 (s.memory p)
  let rr:=Function.update rr 183 (s.memory (p+1))
  let rr:=Function.update rr 184 (s.memory q)
  let rr:=Function.update rr 185 (s.memory (q+1))
  let mm:=Function.update s.memory p (s.memory q)
  let mm:=Function.update mm (p+1) (s.memory (q+1))
  let mm:=Function.update mm q (s.memory p)
  let mm:=Function.update mm (q+1) (s.memory (p+1))
  {s with
    pc:=4
    indices:=Function.update ix 97100 (s.indices 97100+1)
    registers:=rr
    memory:=mm}

theorem sortProgram_length : sortProgram.length=32 := rfl

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute sortProgram 4 s=some (ready s) := by
  simp [execute,step,sortProgram,ready,hp]

theorem prepare_execute (s : MachineState) (hp : s.pc=4)
    (hzero : s.indices 97190=0) (hone : s.indices 97191=1)
    (htwo : s.indices 97192=2) (hguard : s.indices 97100<s.indices 96000) :
    execute sortProgram 6 s=some (prepared s) := by
  simp [execute,step,sortProgram,prepared,hp,hzero,hone,htwo,hguard]

theorem scan_execute (s : MachineState) (hp : s.pc=10)
    (hzero : s.indices 97190=0) (hone : s.indices 97191=1)
    (htwo : s.indices 97192=2) (hguard : s.indices 97101<s.indices 96000) :
    execute sortProgram (scanCost s) s=some (scanBody s) := by
  by_cases h : candidate s<s.registers 180
  · simp only [candidate] at h
    simp [execute,step,sortProgram,scanCost,scanBody,candidate,hp,hzero,hone,htwo,hguard,h]
  · simp only [candidate] at h
    simp [execute,step,sortProgram,scanCost,scanBody,candidate,hp,hzero,hone,htwo,hguard,h]

theorem scan_finish_execute (s : MachineState) (hp : s.pc=10)
    (hguard : ¬s.indices 97101<s.indices 96000) :
    execute sortProgram 1 s=some {s with pc:=18} := by
  simp [execute,step,sortProgram,hp,hguard]

theorem swap_execute (s : MachineState) (hp : s.pc=18)
    (hone : s.indices 97191=1) (htwo : s.indices 97192=2) :
    execute sortProgram 13 s=some (swapped s) := by
  simp [execute,step,sortProgram,swapped,hp,hone,htwo]

theorem finish_execute (s : MachineState) (hp : s.pc=4)
    (hguard : ¬s.indices 97100<s.indices 96000) :
    execute sortProgram 1 s=some {s with pc:=31} := by
  simp [execute,step,sortProgram,hp,hguard]

theorem sort_halted (s : MachineState) (hp : s.pc=31) : Halted sortProgram s := by
  simp [Halted,sortProgram,hp]

theorem scanCost_le (s : MachineState) : scanCost s≤8 := by
  unfold scanCost
  split_ifs <;> omega

end NLAComplexSelectionProgram
end
