module

public import SpectralRegularisation.Implementation.RootBatchPackedSignPrepareColumnWork

@[expose] public section

/-! Advance one preprocessed column. The charged store publishes its
radix encoding and preserves the updated row biases. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.Packed.Prepare
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def startCode : Program := [.indexLiteral 131048 0 1,.indexLiteral 131047 1 2,
 .indexAdd 131046 131040 131048 3,.literal 131040 0 4,.halt]
def startState (s : MachineState) : MachineState :=
  {s with
    pc := 4
    indices := Function.update (Function.update (Function.update s.indices 131048 0) 131047 1) 131046 (s.indices 131040)
    registers := Function.update s.registers 131040 0}
def publishCode : Program := [.indexAdd 131059 131044 131045 1,.write 131059 131040 2,
  .indexAdd 131045 131045 131047 3,.halt]
def publishState (s : MachineState) : MachineState :=
  {s with
    pc := 3
    indices := Function.update (Function.update s.indices 131059 (s.indices 131044+s.indices 131045))
      131045 (s.indices 131045+s.indices 131047)
    memory := Function.update s.memory (s.indices 131044+s.indices 131045) (s.registers 131040)}
def body := sequenceProgram startCode (sequenceProgram columnCode publishCode)

theorem one_column (s : MachineState) (pc : s.pc=0) (col : s.indices 131045<s.indices 131041)
    (apart : s.indices 131042+s.indices 131040*s.indices 131041≤s.indices 131043)
    (out : s.indices 131043+s.indices 131040≤s.indices 131044) :
    ∃ t f,execute body t s=some f ∧ Halted body f ∧ t≤15*s.indices 131040+10 ∧
      f.indices 131045=s.indices 131045+1 ∧
      f.memory (s.indices 131044+s.indices 131045)=
        ∑ i∈Finset.range (s.indices 131040),(matrixCell s i+s.registers 131042)*s.registers 131041^i ∧
      (∀ i<s.indices 131040,f.memory (s.indices 131043+i)=s.memory (s.indices 131043+i)+s.registers 131042*matrixCell s i) ∧
      (∀ x,(x<s.indices 131043 ∨ s.indices 131043+s.indices 131040≤x) → x≠s.indices 131044+s.indices 131045 →
        f.memory x=s.memory x) ∧
      (∀ i,i<131045 ∨ 131059 < i → f.indices i=s.indices i) ∧
      (∀ i,i<131040 ∨ (131040 < i ∧ i<131056) ∨ 131058 < i → f.registers i=s.registers i) := by
  let a:={startState s with pc:=0}
  have head : execute startCode 4 s=some (startState s):=by simp [execute,step,startCode,startState,pc]
  have hh : Halted startCode (startState s):=rfl
  have dims : a.indices 131040=s.indices 131040:=by simp [a,startState]
  obtain ⟨t,z,ex,hz,ct,val,bias,frame,ix,reg⟩:=packed_column a rfl (by simp [a,startState])
    (by simp [a,startState]) (by simp [a,startState]) (by simp [a,startState])
    (by simpa [a,startState] using col) (by simpa [a,startState] using apart)
  let w:={z with pc:=0}
  have one : w.indices 131047=1:=by simpa [w,a,startState] using ix 131047 (by decide) (by decide) (by decide)
  have oldIx (i : ℕ) (clean : i<131046 ∨ 131048 < i ∧ i≠131056 ∧ i≠131057) : w.indices i=s.indices i:=by
    have q:=ix i (by omega) (by omega) (by omega)
    simpa [w,a,startState,show i≠131046 by omega,show i≠131047 by omega,show i≠131048 by omega] using q
  have columns : w.indices 131044=s.indices 131044:=oldIx _ (by decide)
  have j : w.indices 131045=s.indices 131045:=oldIx _ (by decide)
  have endRun : execute publishCode 3 w=some (publishState w):=by simp [execute,step,publishCode,publishState,w]
  have hw : Halted publishCode (publishState w):=rfl
  have sub:=execute_sequence columnCode publishCode a z (publishState w) t 3 ex hz endRun
  have subH:=halted_sequence columnCode publishCode _ hw
  have all:=execute_sequence startCode (sequenceProgram columnCode publishCode) s (startState s) _ 4 (t+1+3) head hh sub
  have st:=halted_sequence startCode (sequenceProgram columnCode publishCode) _ subH
  refine ⟨_,_,all,st,by rw [dims] at ct;omega,?_,?_,?_,?_,?_,?_⟩
  · change (publishState w).indices 131045=_
    simp [publishState,j,one]
  · change (publishState w).memory _=_
    simp only [publishState,columns,j,Function.update_self]
    simpa [w,a,startState,matrixCell] using val
  · intro i hi
    change (publishState w).memory _=_
    have ne : s.indices 131043+i≠s.indices 131044+s.indices 131045:=by omega
    simp only [publishState,columns,j,Function.update_of_ne ne]
    simpa [a,startState,matrixCell,w] using bias i (dims ▸ hi)
  · intro x hx ne
    change (publishState w).memory x=_
    rw [show (publishState w).memory=Function.update w.memory (s.indices 131044+s.indices 131045) (w.registers 131040) by simp [publishState,columns,j],
      Function.update_of_ne ne]
    exact frame x (by simpa [a,startState] using hx)
  · intro i hi
    change (publishState w).indices i=_
    simp [publishState,show i≠131045 by omega,show i≠131059 by omega,oldIx i (by omega)]
  · intro i hi
    have g:=reg i (by omega) (by omega) (by omega) (by omega)
    change z.registers i=s.registers i
    simpa [a,startState,show i≠131040 by omega] using g

end NLARootBatch.Packed.Prepare
end
