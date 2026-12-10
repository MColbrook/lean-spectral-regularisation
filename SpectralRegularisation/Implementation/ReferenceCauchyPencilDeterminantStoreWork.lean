module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

/-! Author leaf for the reference-pencil node sweep. This ordinary program multiplies the
actual determinant in real8/9 by the retained P0 node value and stores one complex output.
No determinant or evaluation is an opcode. -/
noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilDeterminantStore
open DeterministicSpectralRegularisation NLAPolynomialDegree

def storeProgram : Program := [
  .indexLiteral 43206 1 1,.indexAdd 43207 43203 43206 2,
  .indexAdd 43208 43204 43206 3,
  .read 10 43203 4,.read 11 43207 5,
  .mul 12 8 10 6,.mul 13 9 11 7,.sub 14 12 13 8,
  .mul 12 8 11 9,.mul 13 9 10 10,.add 15 12 13 11,
  .write 43204 14 12,.write 43208 15 13,.halt]

def addressReady (s : MachineState) : MachineState :=
  {s with pc:=3,indices:=Function.update (Function.update (Function.update
    s.indices 43206 1) 43207 (s.indices 43203+1)) 43208 (s.indices 43204+1)}

def factorLoaded (s : MachineState) : MachineState :=
  {addressReady s with pc:=5,registers:=Function.update (Function.update
    s.registers 10 (s.memory (s.indices 43203))) 11 (s.memory (s.indices 43203+1))}

def productReady (s : MachineState) : MachineState :=
  let r1:=Function.update (factorLoaded s).registers 12 (s.registers 8*s.memory (s.indices 43203))
  let r2:=Function.update r1 13 (s.registers 9*s.memory (s.indices 43203+1))
  let r3:=Function.update r2 14 (s.registers 8*s.memory (s.indices 43203)-s.registers 9*s.memory (s.indices 43203+1))
  let r4:=Function.update r3 12 (s.registers 8*s.memory (s.indices 43203+1))
  let r5:=Function.update r4 13 (s.registers 9*s.memory (s.indices 43203))
  let r6:=Function.update r5 15 (s.registers 8*s.memory (s.indices 43203+1)+s.registers 9*s.memory (s.indices 43203))
  {factorLoaded s with pc:=11,registers:=r6}

def stored (s : MachineState) : MachineState :=
  let memory1:=Function.update s.memory (s.indices 43204) ((productReady s).registers 14)
  let memory2:=Function.update memory1 (s.indices 43204+1) ((productReady s).registers 15)
  {productReady s with pc:=13,memory:=memory2}

theorem storeProgram_length : storeProgram.length=14 := by rfl

theorem addressReady_execute (s : MachineState) (hp : s.pc=0) :
    execute storeProgram 3 s=some (addressReady s) := by
  simp [execute,step,storeProgram,hp,addressReady]

theorem factorLoaded_execute (s : MachineState) :
    execute storeProgram 2 (addressReady s)=some (factorLoaded s) := by
  simp [execute,step,storeProgram,addressReady,factorLoaded]

theorem productReady_execute (s : MachineState) :
    execute storeProgram 6 (factorLoaded s)=some (productReady s) := by
  simp [execute,step,storeProgram,addressReady,factorLoaded,productReady]

theorem stored_execute (s : MachineState) :
    execute storeProgram 2 (productReady s)=some (stored s) := by
  simp [execute,step,storeProgram,addressReady,factorLoaded,productReady,stored]

theorem storeProgram_execute (s : MachineState) (hp : s.pc=0) :
    execute storeProgram 13 s=some (stored s) := by
  rw [show 13=3+(2+(6+2)) by omega,execute_add,addressReady_execute s hp,Option.bind_some,
    execute_add,factorLoaded_execute,Option.bind_some,execute_add,productReady_execute,Option.bind_some]
  exact stored_execute s

theorem stored_value (s : MachineState) :
    readComplex (stored s).memory (s.indices 43204) 0=
      (⟨s.registers 8,s.registers 9⟩:ℂ)*readComplex s.memory (s.indices 43203) 0 := by
  apply Complex.ext <;>
    simp [stored,productReady,factorLoaded,addressReady,readComplex,Complex.mul_re,Complex.mul_im]

theorem stored_frame (s : MachineState) (address : ℕ)
    (hRe : address≠s.indices 43204) (hIm : address≠s.indices 43204+1) :
    (stored s).memory address=s.memory address := by
  simp [stored,productReady,factorLoaded,addressReady,hRe,hIm]

theorem stored_indices (s : MachineState) (i : ℕ)
    (hSix : i≠43206) (hSeven : i≠43207) (hEight : i≠43208) :
    (stored s).indices i=s.indices i := by
  simp [stored,productReady,factorLoaded,addressReady,hSix,hSeven,hEight]

theorem stored_reals (s : MachineState) (i : ℕ) (hi : 16 ≤ i) :
    (stored s).registers i=s.registers i := by
  simp [stored,productReady,factorLoaded,addressReady,
    show i≠10 by omega,show i≠11 by omega,show i≠12 by omega,
    show i≠13 by omega,show i≠14 by omega,show i≠15 by omega]

theorem stored_halted (s : MachineState) : Halted storeProgram (stored s) := by
  simp [Halted,storeProgram,stored]

end NLAReferenceCauchyPencilDeterminantStore
