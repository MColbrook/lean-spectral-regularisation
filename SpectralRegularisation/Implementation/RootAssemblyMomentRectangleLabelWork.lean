module

public import SpectralRegularisation.Implementation.NaturalDecoderWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANaturalDecoder
def cellListPtr (col:Bool):ℕ:=if col then 190482 else 190480
def cellOrdinal (col:Bool):ℕ:=if col then 185206 else 185205
def cellLabelPort (col:Bool):ℕ:=if col then 185208 else 185207
def readCellLabel (col:Bool):Program:=[.indexAdd 187470 (cellListPtr col) (cellOrdinal col) 1,.read 0 187470 2,.halt]
def cellLabelState (col:Bool)(a:MachineState):MachineState:=
  let atIndex:=a.indices (cellListPtr col)+a.indices (cellOrdinal col)
  {a with pc:=2,indices:=Function.update a.indices 187470 atIndex,registers:=Function.update a.registers 0 (a.memory atIndex)}
def saveCellLabel (col:Bool):List Assignment:=[.literal 187471 0,.add (cellLabelPort col) 1 187471]
def decodeCellLabel (col:Bool):=sequenceProgram (readCellLabel col) (sequenceProgram decoderProgram (program (saveCellLabel col)))

theorem decode_cell_label (col:Bool)(a:MachineState)(pc:a.pc=0)(v:ℕ)
    (word:a.memory (a.indices (cellListPtr col)+a.indices (cellOrdinal col))=(v:ℝ)):
    ∃t f,execute (decodeCellLabel col) t a=some f ∧ Halted (decodeCellLabel col) f ∧ t≤15+11*Nat.clog 2 (v+1) ∧
      f.indices (cellLabelPort col)=v ∧ f.memory=a.memory ∧
      (∀ i, 5 ≤ i → i≠187470 → i≠187471 → i≠cellLabelPort col →f.indices i=a.indices i) ∧
      (∀ i, 4 ≤ i → f.registers i=a.registers i):=by
  let b:=cellLabelState col a
  have read:execute (readCellLabel col) 2 a=some b:=by simp [b,execute,step,readCellLabel,cellLabelState,pc]
  have hb:Halted (readCellLabel col) b:=rfl
  let c:MachineState:={b with pc:=0}
  have value:c.registers 0=(v:ℝ):=by simpa [c,b,cellLabelState] using word
  obtain ⟨u,g,dec,hg,_,cost,val,_,_,_,mem,ix,re⟩:=decoderProgram_correct v c rfl value
  let g0:MachineState:={g with pc:=0}
  obtain ⟨fin,hf,_⟩:=program_correct (saveCellLabel col) g0 rfl
  let f:=run (saveCellLabel col) g0
  have out:f.indices (cellLabelPort col)=v:=by cases col <;>simp [f,run,saveCellLabel,cellLabelPort,applyAssignment,destination,NLANaturalIndexCode.value,g0,val]
  have fm:f.memory=a.memory:=(run_memory _ _).trans mem
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ read hb (execute_sequence _ _ _ _ _ _ _ dec hg fin),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,out,fm,?_,?_⟩
  · change 2+1+(u+1+2)≤_;omega
  · intro i hi ne no dest
    have keep:f.indices i=g.indices i:=by
      change (run (saveCellLabel col) g0).indices i=g0.indices i
      apply run_index_outside;intro act inside eq
      have outside:i∉(saveCellLabel col).map destination:=by simp [saveCellLabel,destination,no,dest]
      exact outside (List.mem_map.mpr ⟨act,inside,eq.symm⟩)
    exact keep.trans ((ix i hi).trans (by simp [c,b,cellLabelState,Function.update_of_ne ne]))
  · intro i hi
    change f.registers i=a.registers i
    apply (congrFun (run_reals (saveCellLabel col) g0) i).trans
    apply (re i hi).trans
    simp [c,b,cellLabelState,Function.update_of_ne (show i≠0 by omega)]
end NLARootBatch.MomentConstruction
end
