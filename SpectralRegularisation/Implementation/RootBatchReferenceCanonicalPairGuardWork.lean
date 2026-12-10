module

public import SpectralRegularisation.Implementation.RootBatchReferenceCanonicalRepresentativeWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCompareSourceOrdinalsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRectangleListPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAFastL1RecordMemory

def canonicalPairGuard:=sequenceProgram (locateOffset 0 (0,0)) (sequenceProgram readRepresentative compareSourceOrdinals)

theorem canonical_pair_guard {n h:ℕ} (x:Fin n→ℂ) (i:Fin n) (B:ℕ) (a:MachineState) (pc:a.pc=0)
    (rad:∀ j,‖x j‖≤2) (saved:a.indices 190570=i.val)
    (rdy:WindowReady x h B (sourceKey (cellWidth h) (x i)) a):
    let I:=sourceKey (cellWidth h) (x i)
    ∃ t f,execute canonicalPairGuard t a=some f ∧ Halted canonicalPairGuard f ∧ t≤27*Nat.clog 2 (n+1)+80 ∧
      LocatedRange x h I (f.indices 190436) (f.indices 190360) ∧ f.indices 190436<f.indices 190360 ∧
      (f.indices 190571=1 ↔ ((spatialPermutation x h).symm i).val=f.indices 190436) ∧
      (f.indices 190571=0 ∨ f.indices 190571=1) ∧ f.memory=a.memory ∧
      (∀ k,190571<k → f.indices k=a.indices k) ∧ ∀ k,190571<k → f.registers k=a.registers k:=by
  intro I
  obtain ⟨u,b,go,hb,uc,bm,range,sort,ix,rx⟩:=locate_offset x h B 0 I (0,0) a pc rad rdy
  have atCenter:offsetCell 0 I (0,0)=I:=by simp [offsetCell]
  rw [atCenter] at range
  have occ:=range.occupied.mpr ⟨i,rfl⟩
  let e:={b with pc:=0}
  have rows:ReadsRows e.memory (e.indices 114352) (sortedCells x h):=by
    change ReadsRows b.memory (b.indices 114352) _;rw [bm,sort];exact rdy.stored.rows
  obtain ⟨v,g,j,look,hg,vc,read,key,earliest,gm,gi,gr⟩:=read_first_representative x h I e rfl rows range occ
  let e':={g with pc:=0}
  have ord:e'.indices 190570=i.val:=(gi 190570 (by decide) (by decide)).trans ((ix 190570 (by decide) (by decide) (by decide) (by decide)).trans saved)
  obtain ⟨w,f,cmp,hf,wc,mark,bin,fm,fr,fi⟩:=compare_source_ordinals e' rfl
  have low:f.indices 190436=b.indices 190436:=(fi _ (by decide)).trans (gi _ (by decide) (by decide))
  have hi:f.indices 190360=b.indices 190360:=(fi _ (by decide)).trans (gi _ (by decide) (by decide))
  have id:j=i ↔ ((spatialPermutation x h).symm i).val=b.indices 190436:=by
    have ej:((spatialPermutation x h).symm j).val=b.indices 190436:=congrArg Fin.val earliest
    constructor
    · rintro rfl;exact ej
    · intro same;apply (spatialPermutation x h).symm.injective;apply Fin.ext;exact ej.trans same.symm
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hb (execute_sequence _ _ _ _ _ _ _ look hg cmp),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,by change LocatedRange x h I (f.indices _) (f.indices _);rwa [low,hi],
    by change f.indices _<f.indices _;rwa [low,hi],?_,bin,fm.trans (gm.trans bm),?_,?_⟩
  · change u+1+(v+1+w)≤_;omega
  · change f.indices 190571=1 ↔ _=f.indices 190436
    rw [low,←id,mark,ord,show e'.indices 185241=j.val from read]
    exact ⟨fun e=>Fin.ext e.symm,fun e=>congrArg Fin.val e.symm⟩
  · intro k ok
    exact (fi _ (by omega)).trans ((gi _ (by omega) (by simp;omega)).trans
      (ix k (by simp [lookupIndexChanges];omega) (by simp [heapChanges];omega) (by omega) (by omega)))
  · intro k ok
    exact (congrFun fr k).trans ((gr _ (by omega)).trans
      (rx k (by simp [lookupRealChanges];omega) (by omega) (by omega) (by omega)))
end NLARootBatch.MomentGeometry
end
