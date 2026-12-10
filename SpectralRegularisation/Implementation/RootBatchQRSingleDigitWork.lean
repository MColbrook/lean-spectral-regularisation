module

public import SpectralRegularisation.Implementation.RootBatchQRTableAppendWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

def appendWeight (adj : Bool) :=if adj then 178010 else 178018
def updateWeight (adj : Bool) :=if adj then 178012 else 178010
def qrSingleDigit (adj : Bool) : Program:=[
  .indexAdd 178020 178002 178010 1,.read 178020 178020 2,.add 178020 178020 178010 3,
  .indexAdd 178021 178004 178010 4,.read 178021 178021 5,
  .mul 178022 178020 (appendWeight adj) 6,.add 178016 178016 178022 7,
  .mul 178022 178020 (updateWeight adj) 8,.add 178021 178021 178022 9,
  .write 178021 178021 10,.mul 178018 178018 178011 11,.halt]
def qrRead (s : MachineState):=s.memory (s.indices 178002+s.indices 178010)+s.registers 178010
def qrDest (s : MachineState):=s.indices 178004+s.indices 178010

/-- One pass updates either the column traversal or the adjoint row
traversal. Reusing this loop twice keeps preparation linear in N. -/
theorem qr_single_digit (adj : Bool) (a : MachineState) (pc : a.pc=0) :
    ∃ f,execute (qrSingleDigit adj) 11 a=some f ∧ Halted (qrSingleDigit adj) f ∧
      f.memory=Function.update a.memory (qrDest a) (a.memory (qrDest a)+qrRead a*a.registers (updateWeight adj)) ∧
      f.registers 178016=a.registers 178016+qrRead a*a.registers (appendWeight adj) ∧
      f.registers 178018=a.registers 178018*a.registers 178011 ∧
      (∀ k,k<178020 → f.indices k=a.indices k) ∧ (∀ k,k<178016 → f.registers k=a.registers k) :=by
  let s1 : MachineState:={a with pc:=1,indices:=Function.update a.indices 178020 (a.indices 178002+a.indices 178010)}
  have e1 : step (qrSingleDigit adj) a=some s1:=by cases adj <;> simp [step,qrSingleDigit,pc,s1]
  let s2 : MachineState:={s1 with pc:=2,registers:=Function.update s1.registers 178020 (a.memory (a.indices 178002+a.indices 178010))}
  have e2 : step (qrSingleDigit adj) s1=some s2:=by cases adj <;> rfl
  let s3 : MachineState:={s2 with pc:=3,registers:=Function.update s2.registers 178020 (qrRead a)}
  have e3 : step (qrSingleDigit adj) s2=some s3:=by cases adj <;> rfl
  let s4 : MachineState:={s3 with pc:=4,indices:=Function.update s3.indices 178021 (qrDest a)}
  have e4 : step (qrSingleDigit adj) s3=some s4:=by cases adj <;> rfl
  let s5 : MachineState:={s4 with pc:=5,registers:=Function.update s4.registers 178021 (a.memory (qrDest a))}
  have e5 : step (qrSingleDigit adj) s4=some s5:=by cases adj <;> rfl
  let s6 : MachineState:={s5 with pc:=6,registers:=Function.update s5.registers 178022 (qrRead a*a.registers (appendWeight adj))}
  have e6 : step (qrSingleDigit adj) s5=some s6:=by cases adj <;> rfl
  let s7 : MachineState:={s6 with pc:=7,registers:=Function.update s6.registers 178016 (a.registers 178016+qrRead a*a.registers (appendWeight adj))}
  have e7 : step (qrSingleDigit adj) s6=some s7:=by cases adj <;> rfl
  let s8 : MachineState:={s7 with pc:=8,registers:=Function.update s7.registers 178022 (qrRead a*a.registers (updateWeight adj))}
  have e8 : step (qrSingleDigit adj) s7=some s8:=by cases adj <;> rfl
  let s9 : MachineState:={s8 with pc:=9,registers:=Function.update s8.registers 178021 (a.memory (qrDest a)+qrRead a*a.registers (updateWeight adj))}
  have e9 : step (qrSingleDigit adj) s8=some s9:=by cases adj <;> rfl
  let s10 : MachineState:={s9 with pc:=10,memory:=Function.update s9.memory (qrDest a) (a.memory (qrDest a)+qrRead a*a.registers (updateWeight adj))}
  have e10 : step (qrSingleDigit adj) s9=some s10:=by cases adj <;> rfl
  let s11 : MachineState:={s10 with pc:=11,registers:=Function.update s10.registers 178018 (a.registers 178018*a.registers 178011)}
  have e11 : step (qrSingleDigit adj) s10=some s11:=by cases adj <;> rfl
  have run10 : execute (qrSingleDigit adj) 1 s10=some s11:=by rw [execute,e11,Option.bind_some];rfl
  have run9 : execute (qrSingleDigit adj) 2 s9=some s11:=by rw [execute,e10,Option.bind_some];exact run10
  have run8 : execute (qrSingleDigit adj) 3 s8=some s11:=by rw [execute,e9,Option.bind_some];exact run9
  have run7 : execute (qrSingleDigit adj) 4 s7=some s11:=by rw [execute,e8,Option.bind_some];exact run8
  have run6 : execute (qrSingleDigit adj) 5 s6=some s11:=by rw [execute,e7,Option.bind_some];exact run7
  have run5 : execute (qrSingleDigit adj) 6 s5=some s11:=by rw [execute,e6,Option.bind_some];exact run6
  have run4 : execute (qrSingleDigit adj) 7 s4=some s11:=by rw [execute,e5,Option.bind_some];exact run5
  have run3 : execute (qrSingleDigit adj) 8 s3=some s11:=by rw [execute,e4,Option.bind_some];exact run4
  have run2 : execute (qrSingleDigit adj) 9 s2=some s11:=by rw [execute,e3,Option.bind_some];exact run3
  have run1 : execute (qrSingleDigit adj) 10 s1=some s11:=by rw [execute,e2,Option.bind_some];exact run2
  have run0 : execute (qrSingleDigit adj) 11 a=some s11:=by rw [execute,e1,Option.bind_some];exact run1
  have go:=run0
  refine ⟨s11,go,by cases adj <;> rfl,rfl,?_,rfl,?_,?_⟩
  · cases adj <;> rfl
  · intro k hk;apply execute_keeps_index _ _ _ _ _ _ go
    unfold programKeepsIndex;simp [qrSingleDigit,Instruction.indexDestination] <;> omega
  · intro k hk;apply NLARealRegisterFrames.execute_keeps_real _ _ _ _ _ _ go
    unfold NLARealRegisterFrames.programKeepsReal;simp [qrSingleDigit,NLARealRegisterFrames.registerDestination] <;> omega
end NLARootBatch.Packed
end
