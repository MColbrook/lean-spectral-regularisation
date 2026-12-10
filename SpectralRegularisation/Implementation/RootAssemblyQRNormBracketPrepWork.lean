module

public import SpectralRegularisation.Implementation.PositivePowerBisectionMachineWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAPositivePowerBisectionMachine

/-- Input word 104 is the requested column precision, and real word 10 is
the squared residual. All higher caller memory remains available. -/
def bracketPrep:Program:=[
  .indexLiteral 101 12 1,.indexMul 100 101 104 2,.indexLiteral 101 6 3,.indexAdd 100 100 101 4,
  .literal 11 2 5,.literal 13 (1/4) 6,.mul 13 10 13 7,.literal 14 4 8,.halt]

def bracketReady (s:MachineState):MachineState:=
  {s with
    pc := 8
    indices :=Function.update (Function.update (Function.update (Function.update s.indices 101 12)
      100 (12*s.indices 104)) 101 6) 100 (12*s.indices 104+6)
    registers :=Function.update (Function.update (Function.update (Function.update s.registers 11 2) 13 (1/4))
      13 (s.registers 10*(1/4))) 14 4}

theorem bracket_prep (s:MachineState) (start:s.pc=0):
    execute bracketPrep 8 s=some (bracketReady s) ∧ Halted bracketPrep (bracketReady s) ∧
    (bracketReady s).indices 100=12*s.indices 104+6 ∧ (bracketReady s).registers 11=2 ∧
    (bracketReady s).registers 10=s.registers 10 ∧ (bracketReady s).registers 13=s.registers 10/4 ∧
    (bracketReady s).registers 14=4 ∧ (bracketReady s).memory=s.memory ∧
    (∀ (i : ℕ), 103 ≤ i → (bracketReady s).indices i=s.indices i) ∧
    (∀ (i : ℕ), 18 ≤ i → (bracketReady s).registers i=s.registers i):=by
  refine ⟨?_,by rfl,by simp [bracketReady],by simp [bracketReady],by simp [bracketReady],?_,by simp [bracketReady],rfl,?_,?_⟩
  · simp [execute,step,bracketPrep,bracketReady,start]
  · simp [bracketReady,div_eq_mul_inv]
  · intro i hi
    simp [bracketReady,Function.update_of_ne (by omega:i≠100),Function.update_of_ne (by omega:i≠101)]
  · intro i hi
    simp [bracketReady,Function.update_of_ne (by omega:i≠11),Function.update_of_ne (by omega:i≠13),Function.update_of_ne (by omega:i≠14)]
end NLARootMixedQR
end
