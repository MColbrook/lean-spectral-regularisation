module

public import SpectralRegularisation.Implementation.RootBatchWidenRowWordValueWork
public import SpectralRegularisation.Implementation.RootBatchWidenPackedIndexWork
public import SpectralRegularisation.Implementation.RootBatchWidenGramTailRowsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def resetTail:List Assignment:=[.literal 187517 0]
def startGram:=sequenceProgram (program resetTail) (physicalRow .top)
theorem start_gram (a:MachineState)(pc:a.pc=0)(m i:ℕ)(width:a.indices 187500=m)(ix:a.indices 187516=i):
    let B:=gramTargetBase (a.indices 187514) m i
    let v:=expandedGram a.memory (a.indices 187511) (a.indices 187512) m i 0
    ∃ t f,execute startGram t a=some f ∧ Halted startGram f ∧ t≤19*m+62 ∧ f.indices 187517=0 ∧
     RowFrame (sweepRegs 187517) realKeeps a f ∧ WordBlock a.memory f.memory B (m+1) v:=by
  intro B v
  let b:=run resetTail a
  let c:={b with pc:=0}
  obtain ⟨pre,stop,_⟩:=program_correct resetTail a pc
  have mem:c.memory=a.memory:=run_memory _ _
  have reg:c.registers=a.registers:=run_reals _ _
  have keep (k:ℕ)(h:k≠187517):c.indices k=a.indices k:=by simp [c,b,resetTail,run,applyAssignment,destination,Function.update_of_ne h]
  have zero:c.indices 187517=0:=by simp [c,b,resetTail,run,applyAssignment,destination,value]
  have w:c.indices 187500=m:=(keep _ (by decide)).trans width
  have tgt:c.indices 187516=i:=(keep _ (by decide)).trans ix
  obtain ⟨u,f,ex,hh,time,row⟩:=physical_moment_row .top c rfl (Or.inl (by simp [copyCount]))
  have addr:rowOutput .top c=B:=by simp [B,rowOutput,expandedPort,outputOffset,tgt,w,keep _ (show (187514:ℕ)≠187517 by decide),gramTargetBase,Nat.mul_assoc]
  have block:=row.block
  rw [mem,addr,w] at block
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ pre stop ex,halted_sequence _ _ _ hh,?_,(row.high _ (by decide) (by decide)).trans zero,
    ⟨fun k h=>(row.high k h.1.1 h.1.2).trans (keep k h.2),fun k h=>(row.reals k h.1 h.2).trans (congrFun reg k)⟩,block.changeValues ?_⟩
  · change 1+1+u≤_;rw [w] at time;omega
  · intro k lt;cases k with
    | zero => change ((c.memory (c.indices 187512+c.indices 187516):ℝ):ℂ)=_;rw [mem,tgt,keep _ (by decide)];rfl
    | succ k => simp [physicalRowValue,copyCount,v,expandedGram]
end NLARootBatch.MomentEmbed
end
