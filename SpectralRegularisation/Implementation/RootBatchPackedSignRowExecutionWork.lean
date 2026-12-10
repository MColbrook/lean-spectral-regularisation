module

public import SpectralRegularisation.Implementation.RootBatchPackedSignDyadicRAMWork
public import SpectralRegularisation.Implementation.RootBatchPackedSignDigitMeaningWork

@[expose] public section

/-! One physical descending radix digit, together with signed row
decoding, output scaling, memory write and retained residue. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def digitHead : Program := [.indexLiteral 131020 0 1,.indexAdd 0 131012 131020 2,
  .copy 0 131004 3,.copy 1 131016 4,.halt]
def headState (s : MachineState) : MachineState :=
  {s with
    pc := 4
    indices := Function.update (Function.update s.indices 131020 0) 0 (s.indices 131012)
    registers := Function.update (Function.update s.registers 0 (s.registers 131004)) 1 (s.registers 131016)}

def digitTail : Program := [.div 131018 131016 131015 1,.div 131019 2 131018 2,
 .indexLiteral 131020 1 3,.indexSub 131011 131011 131020 4,.indexAdd 131021 131013 131011 5,
 .read 131020 131021 6,.mul 131021 131010 131005 7,.sub 131019 131019 131020 8,
 .sub 131019 131019 131021 9,.mul 131019 131017 131019 10,.indexAdd 131021 131014 131011 11,
 .write 131021 131019 12,.sub 131004 131004 2 13,.copy 131016 131018 14,.halt]

def nextRow (s : MachineState) := s.indices 131011-1
def place (s : MachineState) := s.registers 131016/s.registers 131015
def dest (s : MachineState) := s.indices 131014+nextRow s
def bias (s : MachineState) := s.memory (s.indices 131013+nextRow s)
def decoded (s : MachineState) := s.registers 131017*(s.registers 2/place s-bias s-s.registers 131010*s.registers 131005)

def tailState (s : MachineState) : MachineState :=
  let inds := Function.update (Function.update (Function.update (Function.update s.indices 131020 1)
    131011 (nextRow s)) 131021 (s.indices 131013+nextRow s)) 131021 (dest s)
  let regs := Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update s.registers 131018 (place s))
    131019 (s.registers 2/place s)) 131020 (bias s)) 131021 (s.registers 131010*s.registers 131005))
    131019 (s.registers 2/place s-bias s)) 131019 (s.registers 2/place s-bias s-s.registers 131010*s.registers 131005))
    131019 (decoded s)) 131004 (s.registers 131004-s.registers 2)) 131016 (place s)) 131016 (place s)
  ⟨14,regs,inds,Function.update s.memory (dest s) (decoded s)⟩

theorem digit_head (s : MachineState) (pc : s.pc=0) :
    execute digitHead 4 s=some (headState s) ∧ Halted digitHead (headState s) := by
  exact ⟨by simp [execute,step,digitHead,headState,pc],rfl⟩

theorem digit_tail (s : MachineState) (pc : s.pc=0) (b : s.registers 131015≠0) (w : place s≠0) :
    execute digitTail 14 s=some (tailState s) ∧ Halted digitTail (tailState s) := by
  have nz : s.registers 131016/s.registers 131015≠0:=w
  exact ⟨by simp [execute,step,digitTail,tailState,pc,place,nextRow,bias,decoded,dest,b,nz,Function.update_idem],rfl⟩

def rowCode := sequenceProgram digitHead (sequenceProgram dyadicProgram digitTail)

structure RowResult (s f : MachineState) (selected : ℝ) : Prop where
  memory : f.memory=Function.update s.memory (dest s)
    (s.registers 131017*(selected/place s-bias s-s.registers 131010*s.registers 131005))
  residue : f.registers 131004=s.registers 131004-selected
  width : f.registers 131016=place s
  remaining : f.indices 131011=nextRow s
  indices : ∀ i, 3 ≤ i → i≠131011 → i≠131020 → i≠131021 → f.indices i=s.indices i
  registers : ∀ i, 5 ≤ i → i≠131004 → i≠131016 → (i < 131018 ∨ 131022 ≤ i) → f.registers i=s.registers i

theorem physical_row (s : MachineState) (pc : s.pc=0) (b : s.registers 131015≠0) (w : place s≠0) :
    ∃ t f,execute rowCode t s=some f ∧ Halted rowCode f ∧ t≤7*s.indices 131012+25 ∧
      RowResult s f (dyadicSelect (s.indices 131012) (s.registers 131004) (s.registers 131016)) := by
  let h:=headState s
  obtain ⟨eh,hh⟩:=digit_head s pc
  let ready:={h with pc:=0}
  obtain ⟨t,z,ex,hz,val,tc,frame⟩:=select_in_ram ready rfl
  let last:={z with pc:=0}
  have ii (i : ℕ) (lo : 3 ≤ i) (away : i≠131020) : last.indices i=s.indices i := by
    simpa [last,ready,h,headState,show i≠0 by omega,away] using frame.indices i lo
  have rr (i : ℕ) (lo : 5 ≤ i) : last.registers i=s.registers i := by
    simpa [last,ready,h,headState,show i≠0 by omega,show i≠1 by omega] using frame.registers i lo
  have mm : last.memory=s.memory:=frame.memory
  have d2 : last.registers 2=dyadicSelect (s.indices 131012) (s.registers 131004) (s.registers 131016):=by
    simpa [last,ready,h,headState] using val
  have den : place last=place s:=by simp [place,rr]
  have next : nextRow last=nextRow s:=by simp [nextRow,ii]
  have target : dest last=dest s:=by simp [dest,next,ii]
  have rowBias : bias last=bias s:=by simp [bias,next,ii,mm]
  obtain ⟨et,ht⟩:=digit_tail last rfl (by rw [rr];exact b;decide) (den ▸ w)
  have joined:=execute_sequence dyadicProgram digitTail ready z (tailState last) t 14 ex hz et
  have halt:=halted_sequence dyadicProgram digitTail (tailState last) ht
  have all:=execute_sequence digitHead (sequenceProgram dyadicProgram digitTail) s (headState s)
    (relocateState dyadicProgram.length (tailState last)) 4 (t+1+14) eh hh joined
  have done:=halted_sequence digitHead (sequenceProgram dyadicProgram digitTail) _ halt
  refine ⟨_,_,all,done,?_,?_,?_,?_,?_,?_,?_⟩
  · have cost : t≤7*s.indices 131012+5:=by simpa [ready,h,headState] using tc
    omega
  · change (tailState last).memory=_
    simp [tailState,decoded,mm,target,rowBias,den,d2,rr]
  · change (tailState last).registers 131004=_
    simp [tailState,d2,rr]
  · change (tailState last).registers 131016=_
    simp [tailState,den]
  · change (tailState last).indices 131011=_
    simp [tailState,next]
  · intro i lo a1 a2 a3
    change (tailState last).indices i=_
    simp [tailState,a1,a2,a3,ii i lo a2]
  · intro i lo a1 a2 gap
    change (tailState last).registers i=_
    simp [tailState,a1,a2,show i≠131018 by omega,show i≠131019 by omega,
      show i≠131020 by omega,show i≠131021 by omega,rr i lo]

end NLARootBatch.Packed
end
