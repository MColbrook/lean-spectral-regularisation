module

public import SpectralRegularisation.Implementation.RootAssemblyPositiveOrderForkWork
public import SpectralRegularisation.Implementation.RootAssemblyPrivateRunWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPrivateDescent
open DeterministicSpectralRegularisation NLARootAssemblyPrivateArena
  NLABalancedRecoveryStageSequence NLAUniformMatrixScheduler

def switchHeader (test yesLength:ℕ):Program:=[.indexLiteral 13 0 1,.indexBranchLT 13 test 2 (2+yesLength)]
def switchProgram (test:ℕ) (yes no:Program):Program:=
  embedProgram (switchHeader test yes.length) yes (no.map (relocateInstruction (2+yes.length) .halt)) .halt
def switchState (s:MachineState):MachineState:={s with pc:=0,indices:=Function.update s.indices 13 0}

theorem switch_positive (test:ℕ) (yes no:Program) {s f:MachineState} {k:ℕ} (other:test≠13) (take:0<s.indices test)
    (ex:execute yes k (switchState s)=some f) (halt:Halted yes f):
    execute (switchProgram test yes no) (2+k) {s with pc:=0}=some (relocateState 2 f) ∧
      Halted (switchProgram test yes no) (relocateState 2 f):=by
  have go:execute (switchProgram test yes no) 2 {s with pc:=0}=some (relocateState 2 (switchState s)):=by
    simp [execute,step,switchProgram,switchHeader,embedProgram,relocateState,switchState,other,take]
  have run:=embedProgram_execute (switchHeader test yes.length) yes (no.map (relocateInstruction (2+yes.length) .halt)) .halt k (switchState s) f ex
  have hh:=embedProgram_halt_target (switchHeader test yes.length) yes (no.map (relocateInstruction (2+yes.length) .halt)) .halt f halt
  exact ⟨by rw [execute_add,go,Option.bind_some];exact run,hh⟩

def switchBefore (test:ℕ) (yes:Program):Program:=
  switchHeader test yes.length ++ yes.map (relocateInstruction 2 .halt)
theorem switch_before_length (test:ℕ) (yes:Program):(switchBefore test yes).length=2+yes.length:=by simp [switchBefore,switchHeader];omega
theorem switch_second_shape (test:ℕ) (yes no:Program):embedProgram (switchBefore test yes) no [] .halt=switchProgram test yes no:=by
  have uniform:yes.length+1+1=2+yes.length:=by omega
  simp [embedProgram,switchProgram,switchBefore,switchHeader,uniform]

theorem switch_zero (test:ℕ) (yes no:Program) {s f:MachineState} {k:ℕ} (other:test≠13) (take:s.indices test=0)
    (ex:execute no k (switchState s)=some f) (halt:Halted no f):
    execute (switchProgram test yes no) (2+k) {s with pc:=0}=some (relocateState (2+yes.length) f) ∧
      Halted (switchProgram test yes no) (relocateState (2+yes.length) f):=by
  have go:execute (switchProgram test yes no) 2 {s with pc:=0}=some (relocateState (2+yes.length) (switchState s)):=by
    simp [execute,step,switchProgram,switchHeader,embedProgram,relocateState,switchState,other,take]
  have run:=embedProgram_execute (switchBefore test yes) no [] .halt k (switchState s) f ex
  have hh:=embedProgram_halt_target (switchBefore test yes) no [] .halt f halt
  rw [switch_second_shape,switch_before_length] at run hh
  exact ⟨by rw [execute_add,go,Option.bind_some];exact run,hh⟩

theorem switch_sim {a:ℕ} {old:ℕ→ℝ} {raw phys:MachineState}
    (s:Sim 1 (a+1) old raw {phys with pc:=0}):
    Sim 1 (a+1) old raw (switchState phys):=by
  refine ⟨s.pc,?_,?_,s.regs,?_,s.memory,s.outside⟩
  · simpa only [switchState,Function.update_of_ne (by decide:(0:ℕ)≠13)] using s.offset
  · simpa only [switchState,Function.update_of_ne (by decide:(2:ℕ)≠13)] using s.stride
  · intro i;simpa only [switchState,Function.update_of_ne (by unfold bank;omega : bank 1 i≠13)] using s.idx i
end NLARootAssemblyPrivateDescent
end
