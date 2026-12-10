module

public import SpectralRegularisation.Implementation.RootBatchReferenceFineScheduleFramesWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentPrepareSpatialRankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
def zeroPairCenter:Program:=[.literal 190495 0 1,.literal 190496 0 2,.halt]
def centeredPairState (a:MachineState):MachineState:={a with pc:=2,registers:=Function.update (Function.update a.registers 190495 0) 190496 0}
def inspectFineOrdinal:=sequenceProgram zeroPairCenter scheduleFineCell
theorem zero_pair_center (a:MachineState) (pc:a.pc=0):
    execute zeroPairCenter 2 a=some (centeredPairState a) ∧ Halted zeroPairCenter (centeredPairState a):=by
  exact ⟨by simp [zeroPairCenter,execute,step,pc,centeredPairState],rfl⟩
theorem inspect_fine_ordinal {n h T B:ℕ} (x:Fin n→ℂ) (rows:List (Fin n)) (a:MachineState)
    (pc:a.pc=0) (rdy:SpatialLevelReady x h B a) (dep:a.indices 190302=T) (hT:h≤T) (rad:∀ i,‖x i‖≤2)
    (words:StoredOrdinals rows (a.indices 190480) a.memory) (fit:a.indices 190575<rows.length)
    (paths:∀ i,PathWords x T (a.indices 190340) a.memory i):
    let i:=rows[a.indices 190575]
    let I:=sourceKey (cellWidth h) (x i)
    ∃ t f,execute inspectFineOrdinal t a=some f ∧ Halted inspectFineOrdinal f ∧ t≤38*Nat.clog 2 (n+1)+120 ∧
      LocatedRange x h I (f.indices 190436) (f.indices 190360) ∧ f.indices 190436<f.indices 190360 ∧
      (f.indices 190571=1 ↔ ((spatialPermutation x h).symm i).val=f.indices 190436) ∧
      (f.indices 190571=0 ∨ f.indices 190571=1) ∧ f.memory=a.memory ∧
      (∀ q,fineIndexKept q → f.indices q=a.indices q) ∧ ∀ q,fineRealKept q → f.registers q=a.registers q:=by
  intro i I
  obtain ⟨zero,hz⟩:=zero_pair_center a pc
  let e:MachineState:={(centeredPairState a) with pc:=0}
  have rr(q:ℕ)(qx:q≠190495)(qy:q≠190496):e.registers q=a.registers q:=by simp [e,centeredPairState,Function.update_of_ne,qx,qy]
  have ready:WindowReady x h B (0,0) e:=⟨rdy.dimension,rdy.level,rdy.stride,rdy.startAddr,rdy.depth,rdy.leaves,
    (rr _ (by decide) (by decide)).trans rdy.radix,by simp [e,centeredPairState],by simp [e,centeredPairState],rdy.room,rdy.stored⟩
  obtain ⟨t,f,go,hf,cost,ran,occ,flag,bin,mem,idx,real⟩:=schedule_fine_cell_frames x rows (0,0) e rfl ready dep hT rad words fit paths
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ zero hz go,halted_sequence _ _ _ hf,by omega,ran,occ,flag,bin,mem,idx,?_⟩
  intro q keep;have g:=keep.2.2;simp at g
  exact (real q keep).trans (rr q (by tauto) (by tauto))
end NLARootBatch.MomentGeometry
end
