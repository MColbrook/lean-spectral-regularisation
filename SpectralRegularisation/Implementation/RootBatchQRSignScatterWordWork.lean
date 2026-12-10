module

public import SpectralRegularisation.Implementation.RootBatchQRSignGroupSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

def signScatterWord : Program:=[
  .indexAdd 179020 1 1 1,.indexAdd 179020 179013 179020 2,.indexAdd 179022 179009 179011 3,
  .indexAdd 179023 179022 179001 4,.read 179020 179022 5,.read 179021 179023 6,
  .write 179020 179020 7,.indexLiteral 179021 1 8,.indexAdd 179020 179020 179021 9,.write 179020 179021 10,.halt]
def signScatterAddress (a : MachineState):ℕ:=a.indices 179013+(a.indices 1+a.indices 1)
def signRealSrc (a : MachineState):ℕ:=a.indices 179009+a.indices 179011
def signImagSrc (a : MachineState):ℕ:=signRealSrc a+a.indices 179001

def signScatterWritten (a : MachineState):MachineState:=
  {a with
    pc:=10
    indices:=Function.update (Function.update (Function.update (Function.update a.indices 179022 (signRealSrc a)) 179023 (signImagSrc a)) 179021 1) 179020 (signScatterAddress a+1)
    registers:=Function.update (Function.update a.registers 179020 (a.memory (signRealSrc a))) 179021 (a.memory (signImagSrc a))
    memory:=Function.update (Function.update a.memory (signScatterAddress a) (a.memory (signRealSrc a))) (signScatterAddress a+1) (a.memory (signImagSrc a))}

theorem sign_scatter_word (a : MachineState) (pc : a.pc=0):
    execute signScatterWord 10 a=some (signScatterWritten a) ∧ Halted signScatterWord (signScatterWritten a):=by
  refine ⟨?_,rfl⟩
  simp [signScatterWord,signScatterWritten,execute,step,pc,signScatterAddress,signRealSrc,signImagSrc,Function.update_apply]
  funext i;by_cases v : i=179020 <;> by_cases w : i=179021 <;> by_cases x : i=179022 <;> by_cases y : i=179023 <;> simp_all

theorem sign_scatter_written (a : MachineState) :
    (signScatterWritten a).memory (signScatterAddress a)=a.memory (signRealSrc a) ∧
    (signScatterWritten a).memory (signScatterAddress a+1)=a.memory (signImagSrc a) ∧
    (∀ x,x≠signScatterAddress a → x≠signScatterAddress a+1 → (signScatterWritten a).memory x=a.memory x) ∧
    ∀ k,k<179020 ∨ 179023<k → (signScatterWritten a).indices k=a.indices k:=by
  refine ⟨by simp [signScatterWritten],by simp [signScatterWritten],?_,?_⟩
  · intro x hx hy;simp [signScatterWritten,Function.update_of_ne hx,Function.update_of_ne hy]
  · intro k hk;simp [signScatterWritten,Function.update_of_ne (show k≠179020 by omega),Function.update_of_ne (show k≠179021 by omega),
      Function.update_of_ne (show k≠179022 by omega),Function.update_of_ne (show k≠179023 by omega)]
end NLARootBatch.Packed
end
