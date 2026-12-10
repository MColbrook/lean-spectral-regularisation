module

public import SpectralRegularisation.Implementation.HullInsertLoopMachineWork
public import SpectralRegularisation.Implementation.HullCoefficientStreamWork

@[expose] public section

noncomputable section

set_option maxRecDepth 8192

namespace NLAHullCoefficientScanControl

open DeterministicSpectralRegularisation NLAHullWordStack NLAHullCoefficientStream
open NLAHullInsertControlMachine (insertProgram insertProgram_length)

def scanPrefix : Program := [
  .indexLiteral 170 0 1,.indexLiteral 173 0 2,.indexLiteral 179 0 3,
  .indexLiteral 177 1 4,.indexLiteral 178 2 5,.literal 232 0 6,
  .indexBranchLT 173 175 7 163,
  .indexAdd 172 173 179 8,.indexMul 185 173 178 9,.indexAdd 184 174 185 10,
  .read 233 184 11,.indexAdd 184 184 177 12,.read 234 184 13,
  .mul 233 233 233 14,.mul 234 234 234 15,.add 227 233 234 16,
  .branchLT 232 227 17 161]

/-- Dense interleaved coefficient words are scanned directly. The controller
    computes each norm-square, skips exact zeros and calls the fixed hull
    insertion program. Count175,inputBase174,stackBase171 are ordinary inputs. -/
def scanProgram : Program := embedProgram scanPrefix insertProgram [.indexAdd 173 173 177 6,.halt]
  (.indexLiteral 177 1 162)

theorem scanPrefix_length : scanPrefix.length = 17 := by decide
theorem scanProgram_length : scanProgram.length = 164 := by decide

def scanReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 170 0
  let ix := Function.update ix 173 0
  let ix := Function.update ix 179 0
  let ix := Function.update ix 177 1
  let ix := Function.update ix 178 2
  {s with pc := 6,indices := ix,registers := Function.update s.registers 232 0}

theorem scanReady_execute (s : MachineState) (hpc : s.pc = 0) :
    execute scanProgram 6 s = some (scanReady s) := by
  simp [execute,step,scanProgram,embedProgram,scanPrefix,hpc,scanReady]

theorem scanGuard_execute (s : MachineState) (hpc : s.pc = 6) :
    execute scanProgram 1 s = some {s with pc := if s.indices 173 < s.indices 175 then 7 else 163} := by
  simp [execute,step,scanProgram,embedProgram,scanPrefix,hpc]

def coefficientReady (s : MachineState) : MachineState :=
  let j := s.indices 173
  let address := s.indices 174+2*j
  let x := s.memory address
  let y := s.memory (address+1)
  let ix := Function.update s.indices 172 j
  let ix := Function.update ix 185 (2*j)
  let ix := Function.update ix 184 (address+1)
  let regs := Function.update s.registers 233 x
  let regs := Function.update regs 234 y
  let regs := Function.update regs 233 (x*x)
  let regs := Function.update regs 234 (y*y)
  {s with pc := 16,indices := ix,registers := Function.update regs 227 (x*x+y*y)}

theorem coefficientReady_execute (s : MachineState) (hpc : s.pc = 7)
    (hOne : s.indices 177 = 1) (hTwo : s.indices 178 = 2) (hZero : s.indices 179 = 0) :
    execute scanProgram 9 s = some (coefficientReady s) := by
  simp [execute,step,scanProgram,embedProgram,scanPrefix,hpc,hOne,hTwo,hZero,
    coefficientReady,Nat.mul_comm 2]

theorem coefficientReady_word (s : MachineState) :
    (coefficientReady s).registers 227 = squareWord s.memory (s.indices 174) (s.indices 173) := by
  simp [coefficientReady,squareWord,pow_two]

theorem coefficientDecision_execute (s : MachineState) (hpc : s.pc = 16) :
    execute scanProgram 1 s = some {s with pc := if s.registers 232 < s.registers 227 then 17 else 161} := by
  simp [execute,step,scanProgram,embedProgram,scanPrefix,hpc]

theorem scanAdvance_execute (s : MachineState) (hpc : s.pc = 161) :
    execute scanProgram 2 s = some {s with
      pc := 6
      indices := Function.update (Function.update s.indices 177 1) 173 (s.indices 173+1)} := by
  have hAt : scanProgram[161]? = some (.indexLiteral 177 1 162) := by decide
  have hNext : scanProgram[162]? = some (.indexAdd 173 173 177 6) := by decide
  simp [execute,step,hpc,hAt,hNext]

theorem scan_halted (s : MachineState) (hpc : s.pc = 163) : Halted scanProgram s := by
  have hAt : scanProgram[163]? = some .halt := by decide
  simpa only [Halted,hpc] using hAt

end NLAHullCoefficientScanControl

end
