module

public import SpectralRegularisation.Implementation.AdjugateProgramWork
public import SpectralRegularisation.Implementation.AdjugateMinorAlgebraWork

@[expose] public section

noncomputable section
namespace NLAAdjugateScalarStages
open DeterministicSpectralRegularisation NLAAdjugateProgram NLAAdjugateMinorAlgebra

def realReady (s : MachineState) : MachineState :=
 {s with pc:=3,registers:=Function.update (Function.update (Function.update s.registers 32 1) 34 0) 33 1}

def rowStarted (s : MachineState) : MachineState :=
 {s with pc:=2,indices:=Function.update s.indices 54005 0, registers:=Function.update s.registers 33 (s.registers 32)}

def writtenValue (s : MachineState) : ℂ := ⟨s.registers 8*s.registers 33,s.registers 9*s.registers 33⟩

def storedState (s : MachineState) : MachineState :=
 {s with pc:=8, registers:=Function.update (Function.update (Function.update s.registers 8 (s.registers 8*s.registers 33)) 9 (s.registers 9*s.registers 33)) 33 (-s.registers 33), indices:=Function.update (Function.update s.indices 54013 (s.indices 54013+2)) 54005 (s.indices 54005+1), memory:=Function.update (Function.update s.memory (s.indices 54013) (s.registers 8*s.registers 33)) (s.indices 54013+1) (s.registers 9*s.registers 33)}

def rowAdvanced (s : MachineState) : MachineState :=
 {s with pc:=2,indices:=Function.update s.indices 54004 (s.indices 54004+1), registers:=Function.update s.registers 32 (-s.registers 32)}

theorem realSetup_execute (s : MachineState) (hp : s.pc=0) :
 execute realSetupProgram 3 s=some (realReady s) ∧ Halted realSetupProgram (realReady s) := by
 constructor <;> simp [execute,step,Halted,hp,realSetupProgram,realReady]

theorem rowStart_execute (s : MachineState) (hp : s.pc=0) :
 execute rowStartProgram 2 s=some (rowStarted s) ∧ Halted rowStartProgram (rowStarted s) := by
 constructor <;> simp [execute,step,Halted,hp,rowStartProgram,rowStarted]

theorem store_execute (s : MachineState) (hp : s.pc=0)
 (hOne : s.indices 54099=1) (hZero : s.registers 34=0) :
 execute storeProgram 8 s=some (storedState s) ∧ Halted storeProgram (storedState s) := by
 constructor <;> simp [execute,step,Halted,hp,storeProgram,storedState,hOne,hZero,Nat.add_assoc]

theorem rowAdvance_execute (s : MachineState) (hp : s.pc=0)
 (hOne : s.indices 54099=1) (hZero : s.registers 34=0) :
 execute rowAdvanceProgram 2 s=some (rowAdvanced s) ∧ Halted rowAdvanceProgram (rowAdvanced s) := by
 constructor <;> simp [execute,step,Halted,hp,rowAdvanceProgram,rowAdvanced,hOne,hZero]

theorem stored_value (s : MachineState) :
 readComplex (storedState s).memory (s.indices 54013) 0=writtenValue s := by
 apply Complex.ext <;> simp [readComplex,storedState,writtenValue]

theorem stored_frame (s : MachineState) :
 ∀ x,x<s.indices 54013 ∨ s.indices 54013+2 ≤ x → (storedState s).memory x=s.memory x := by
 intro x hx
 have h0 : x≠s.indices 54013 := by omega
 have h1 : x≠s.indices 54013+1 := by omega
 simp [storedState,h0,h1]

theorem stored_high_indices (s : MachineState) :
 ∀ i,54100 ≤ i → (storedState s).indices i=s.indices i := by
 intro i hi
 simp [storedState,show i≠54013 by omega,show i≠54005 by omega]

theorem stored_high_reals (s : MachineState) :
 ∀ i,40 ≤ i → (storedState s).registers i=s.registers i := by
 intro i hi
 simp [storedState,show i≠8 by omega,show i≠9 by omega,show i≠33 by omega]

end NLAAdjugateScalarStages
end
