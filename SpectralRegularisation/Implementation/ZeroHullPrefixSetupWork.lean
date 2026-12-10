module

/- Exact charged setup states for the fixed zero-root prefix writer. -/
public import SpectralRegularisation.Implementation.ZeroHullPrefixControlWork

@[expose] public section

noncomputable section
namespace NLAZeroHullPrefixSetup
open DeterministicSpectralRegularisation NLAZeroHullPrefixControl

def loadReady (s : MachineState) : MachineState :=
  {s with pc := 2,indices := Function.update (Function.update s.indices 7 0) 5 (s.indices 171)}

def powerReady (s : MachineState) : MachineState :=
  {s with
    pc := 5
    indices := Function.update (Function.update (Function.update s.indices 3505 3)
      3506 (s.indices 197+3)) 3507 (s.indices 1+s.indices 7)
    registers := Function.update (Function.update s.registers 0 ((s.indices 197+3 : ℕ) : ℝ)) 5 (1/2)}

def enlargeReady (s : MachineState) : MachineState :=
  {s with
    pc := 3
    indices := Function.update s.indices 141 (s.indices 195+s.indices 7)
    registers := Function.update (Function.update s.registers 13 0) 14 (s.registers 4)}

def writerReady (s : MachineState) : MachineState :=
  {s with
    pc := 2
    indices := Function.update (Function.update s.indices 160 0)
      161 (s.indices 3507+s.indices 7)}

theorem loadSetup_correct (s : MachineState) (hpc : s.pc = 0) :
    execute loadSetup 2 s = some (loadReady s) ∧ Halted loadSetup (loadReady s) := by
  constructor
  · simp [execute,step,loadSetup,hpc,loadReady]
  · rfl

theorem powerSetup_correct (s : MachineState) (hpc : s.pc = 0) :
    execute powerSetup 5 s = some (powerReady s) ∧ Halted powerSetup (powerReady s) := by
  constructor
  · simp [execute,step,powerSetup,hpc,powerReady]
  · rfl

theorem enlargeSetup_correct (s : MachineState) (hpc : s.pc = 0) :
    execute enlargeSetup 3 s = some (enlargeReady s) ∧ Halted enlargeSetup (enlargeReady s) := by
  constructor
  · simp [execute,step,enlargeSetup,hpc,enlargeReady]
  · rfl

theorem writerSetup_correct (s : MachineState) (hpc : s.pc = 0) :
    execute writerSetup 2 s = some (writerReady s) ∧ Halted writerSetup (writerReady s) := by
  constructor
  · simp [execute,step,writerSetup,hpc,writerReady]
  · rfl

end NLAZeroHullPrefixSetup
end
