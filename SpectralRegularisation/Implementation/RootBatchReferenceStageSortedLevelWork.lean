module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellLevelStorageWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedCellKeysWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode
open NLAFastL1Record NLAFastL1RecordMemory NLAFastL1RecordMergeSortProgram

def stageSortedLevel:=sequenceProgram (program stageCellRows) (sequenceProgram (countedGroups emitCellRecord) sortProgram)
theorem stage_sorted_level (n d T h:ℕ) (x:Fin (n-d)→ℂ) (a:MachineState) (pc:a.pc=0)
    (dim:a.indices 180000=n) (cut:a.indices 185150=d) (depth:a.indices 190302=T) (level:a.indices 190345=h)
    (fit:h≤T) (bound:a.indices 190340+(n-d)*pathSize T≤a.indices 31)
    (paths:∀ i,PathWords x T (a.indices 190340) a.memory i):
    let m:=n-d
    ∃ t f,execute stageSortedLevel t a=some f ∧ Halted stageSortedLevel f ∧
      t≤Nat.clog 2 m*(64*m+7)+19*m+26 ∧
      ReadsRows f.memory (f.indices 114352) (sortedCells x h) ∧
      (f.indices 114352=a.indices 31 ∨ f.indices 114352=a.indices 31+3*m) ∧
      f.indices 114310=m ∧ f.indices 31=a.indices 31+6*m ∧
      (∀ y,y<a.indices 31 ∨ a.indices 31+6*m≤y → f.memory y=a.memory y) ∧
      (∀ k,k∉rowStageChanges → k∉recordWriterChanges → (k<114320 ∨ 114373≤k) → f.indices k=a.indices k) ∧
      ∀ k,6≤k → (k<190347 ∨ 190349<k) → f.registers k=a.registers k:=by
  intro m
  obtain ⟨pre,hp,_⟩:=program_correct stageCellRows a pc
  let b:={run stageCellRows a with pc:=0}
  obtain ⟨count,realN,src,dst,other,front,_,_,_,mem,regs,ix⟩:=stage_cell_rows a n d dim cut
  have bp:b.indices 190340=a.indices 190340:=ix 190340 (by decide)
  have dep:b.indices 190302=T:=(ix 190302 (by decide)).trans depth
  have lev:b.indices 190345=h:=(ix 190345 (by decide)).trans level
  have mx:b.memory=a.memory:=mem
  have grid:∀ i,PathWords x T (a.indices 190340) b.memory i:=by rw [mx];exact paths
  obtain ⟨u,c,emit,he,cu,rows,away,cii,crr⟩:=emit_all_level_rows x h T (a.indices 190340) (a.indices 31) b rfl count dep lev bp dst fit bound grid
  let e:={c with pc:=0}
  have ec:e.indices 114310=m:=(cii _ (by decide)).trans realN
  have sp:e.indices 114311=a.indices 31:=(cii _ (by decide)).trans src
  have dp:e.indices 114312=a.indices 31+3*m:=(cii _ (by decide)).trans other
  have rowsE:∀ i,CellTableWords x h (a.indices 31) e.memory i:=rows
  obtain ⟨v,f,sort,hs,ordered,sides,frame,fi,fr,vc⟩:=sort_cell_rows x h (a.indices 31) (a.indices 31+3*m) e rfl rowsE ec sp dp (Or.inr le_rfl)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ pre hp (execute_sequence _ _ _ _ _ _ _ emit he sort),
    halted_sequence _ _ _ (halted_sequence _ _ _ hs),?_,ordered,sides,(fi _ (by decide)).trans ec,
    (fi _ (by decide)).trans ((cii _ (by decide)).trans front),?_,?_,?_⟩
  · change 13+1+(u+1+v)≤_;change u≤19*m+4 at cu;change v≤Nat.clog 2 m*(64*m+7)+7 at vc;omega
  · intro y outside;change f.memory y=a.memory y
    rw [frame y (by omega) (by omega)]
    change c.memory y=a.memory y
    exact (away y (by omega)).trans (congrFun mx y)
  · intro k s0 s1 s2;exact (fi k s2).trans ((cii k s1).trans (ix k s0))
  · intro k big near;exact (fr k big).trans ((crr k near).trans (congrFun regs k))
end NLARootBatch.MomentGeometry
end
