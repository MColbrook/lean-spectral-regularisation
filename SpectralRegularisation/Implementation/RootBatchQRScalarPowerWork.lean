module

public import SpectralRegularisation.Implementation.RootBatchQRAppendSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
def qrPower : Program:=[.literal 178205 1 1,.indexLiteral 178210 0 2,.indexLiteral 178211 1 3,
  .indexBranchLT 178210 178212 4 6,.mul 178205 178205 178206 5,.indexAdd 178210 178210 178211 3,.halt]
def qrPowerState (a : MachineState) (j pc : ℕ):MachineState:=
  {a with
    pc:=pc
    registers:=Function.update a.registers 178205 ((a.registers 178206)^j)
    indices:=Function.update (Function.update a.indices 178211 1) 178210 j}
theorem qr_power (a : MachineState) (pc : a.pc=0) :
    execute qrPower (3*a.indices 178212+4) a=some (qrPowerState a (a.indices 178212) 6) ∧
    Halted qrPower (qrPowerState a (a.indices 178212) 6):=by
  have start : execute qrPower 3 a=some (qrPowerState a 0 3):=by
    simp [execute,step,qrPower,qrPowerState,pc]
    funext i;by_cases e : i=178210 <;> by_cases f : i=178211 <;> simp [Function.update_apply,e,f]
  have loop (r j : ℕ) (sum : j+r=a.indices 178212) :
      execute qrPower (3*r+1) (qrPowerState a j 3)=some (qrPowerState a (a.indices 178212) 6):=by
    induction r generalizing j with
    | zero=>have eq : j=a.indices 178212:=by omega
            subst j;simp [execute,step,qrPower,qrPowerState]
    | succ rem ih=>
      have lt : j<a.indices 178212:=by omega
      have next : execute qrPower 3 (qrPowerState a j 3)=some (qrPowerState a (j+1) 3):=by
        simp [execute,step,qrPower,qrPowerState,lt,pow_succ,Function.update_self]
      rw [show 3*(rem+1)+1=3+(3*rem+1) by omega,execute_add,next,Option.bind_some]
      exact ih (j+1) (by omega)
  refine ⟨?_,rfl⟩
  rw [show 3*a.indices 178212+4=3+(3*a.indices 178212+1) by omega,execute_add,start,Option.bind_some]
  exact loop _ 0 (by omega)
end NLARootBatch.Packed
end
