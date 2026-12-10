module


public import SpectralRegularisation.Implementation.RootAssemblyGridStoppedShiftWork
public import SpectralRegularisation.Implementation.RootAssemblyPrivateRunWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridOrigin
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootAssemblyPrivateArena
  NLARootAssemblyPrivateDescent NLARootAssemblyGridCompact NLARootAssemblyGridRadius

def viewpoint (base : ℕ) (f : MachineState) : MachineState where
  pc:=0
  registers:=fun i=>f.registers (bank 0 i)
  indices:=fun i=>f.indices (bank 0 i)
  memory:=fun j=>f.memory (base+4*j)

theorem viewpoint_sim (base : ℕ) (f : MachineState) (off : f.indices 0=base) (stride : f.indices 2=4) :
    Sim 0 (base+(0:Fin 4).val) f.memory (viewpoint base f) {f with pc:=0} :=
  ⟨rfl,off,stride,fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _ _=>rfl⟩

def restore : Program := [.indexLiteral 150110 0 1,.indexAdd 0 150082 150110 2,.halt]
def restored (s : MachineState) : MachineState where
  pc:=2
  indices:=Function.update (Function.update s.indices 150110 0) 0 (s.indices 150082)
  registers:=s.registers
  memory:=s.memory

theorem restore_run (s : MachineState) :
    execute restore 2 {s with pc:=0}=some (restored s) ∧ Halted restore (restored s) := by
  constructor
  · simp [execute,step,restore,restored]
  · rfl

def parentShift := sequenceProgram restore stoppedShift

def ValidShift (s f : MachineState) : Prop :=
  let n:=s.indices 0
  let ell:=s.indices 114013
  let p:=(kept s n).length
  let δ:=s.registers 90000
  let z : ℂ:=⟨f.registers 8,f.registers 13⟩
  ‖z‖<δ/1024 ∧ ∀ (i : Fin p) (j : Fin ell),
    δ/1048576*max (1/(n:ℝ)) (NLASpectralBounds.nearestGap (fun a : Fin n=>oldValue s a) (retainedLabels s i)/Real.sqrt ell)
      ≤ ‖oldValue s (retainedLabels s i)-(2*childValue s ell j+z)‖

end NLARootAssemblyGridOrigin
end
