module

public import SpectralRegularisation.Implementation.RootBatchReferenceTestLocatedTargetWork
public import SpectralRegularisation.Implementation.RootBatchReferenceVisitWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAFastL1RecordMemory

def inspectTargetOffset (K:ℕ) (o:Offset K):Program:=sequenceProgram (locateOffset K o) testLocatedTarget
def completedProbeIndex (k:ℕ):Prop:=targetProbeIndexKept k ∧ k∉lookupIndexChanges ∧ k∉heapChanges ∧ k≠190438 ∧ k≠190436
def completedProbeReal (k:ℕ):Prop:=targetProbeRealKept k ∧ k∉lookupRealChanges ∧ k≠190361 ∧ k≠190363 ∧ k≠190438
instance (k:ℕ):Decidable (completedProbeIndex k):=by unfold completedProbeIndex;infer_instance
instance (k:ℕ):Decidable (completedProbeReal k):=by unfold completedProbeReal;infer_instance

theorem inspect_target_offset {n T h:ℕ} (x:Fin n→ℂ) (z:ℂ) (K start:ℕ) (I:GridKey) (o:Offset K)
    (a:MachineState) (pc:a.pc=0) (rad:∀ i,‖x i‖≤2) (ready:WindowReady x h start I a)
    (depth:a.indices 190302=T) (fit:h≤T) (paths:∀ i,PathWords x T (a.indices 190340) a.memory i) (point:pointAt a=z):
    let J:=offsetCell K I o
    ∃ t f,execute (inspectTargetOffset K o) t a=some f ∧ Halted (inspectTargetOffset K o) f ∧
      t≤27*Nat.clog 2 (n+1)+179 ∧ (f.indices 190535=1 ↔ J∈acceptedKeys x z T h) ∧
      (f.indices 190535=0 ∨ f.indices 190535=1) ∧ LocatedRange x h J (f.indices 190436) (f.indices 190360) ∧
      f.memory=a.memory ∧ WindowReady x h start I f ∧
      (∀ k,completedProbeIndex k → f.indices k=a.indices k) ∧ ∀ k,completedProbeReal k → f.registers k=a.registers k:=by
  intro J
  let B:=start+h*levelStorageWords n
  obtain ⟨u,b,loc,hb,uc,bm,range,bank,bi,br⟩:=locate_offset x h start K I o a pc rad ready
  let e:={b with pc:=0}
  have em:e.memory=a.memory:=bm
  have rows:ReadsRows e.memory (e.indices 114352) (sortedCells x h):=by
    change ReadsRows e.memory (b.indices 114352) _;rw [em,bank];exact ready.stored.rows
  have ep:pointAt e=z:=by
    rw [←point];apply Complex.ext
    · exact br 190410 (by decide) (by decide) (by decide) (by decide)
    · exact br 190411 (by decide) (by decide) (by decide) (by decide)
  have ps:∀ i,PathWords x T (e.indices 190340) e.memory i:=by
    rw [em,show e.indices 190340=a.indices 190340 from bi 190340 (by decide) (by decide) (by decide) (by decide)];exact paths
  obtain ⟨v,f,chk,hf,vc,flag,bin,mem,radix,fi,fr⟩:=test_located_target x z J e rfl rows range
    ((bi 190302 (by decide) (by decide) (by decide) (by decide)).trans depth)
    ((bi 190345 (by decide) (by decide) (by decide) (by decide)).trans ready.level) fit ps
    ((br 190368 (by decide) (by decide) (by decide) (by decide)).trans ready.radix) ep
  have fj(k:ℕ)(allow:completedProbeIndex k):f.indices k=a.indices k:=
    (fi k allow.1).trans (bi k allow.2.1 allow.2.2.1 allow.2.2.2.1 allow.2.2.2.2)
  have rr(k:ℕ)(allow:completedProbeReal k):f.registers k=a.registers k:=
    (fr k allow.1).trans (br k allow.2.1 allow.2.2.1 allow.2.2.2.1 allow.2.2.2.2)
  have fm:f.memory=a.memory:=mem.trans em
  have same:LocatedRange x h J (f.indices 190436) (f.indices 190360):=by
    rw [fi 190436 (by decide),fi 190360 (by decide)];exact range
  have ok:WindowReady x h start I f:=by
    refine ⟨(fj 190490 (by decide)).trans ready.dimension,(fj 190345 (by decide)).trans ready.level,
      (fj 190492 (by decide)).trans ready.stride,(fj 190491 (by decide)).trans ready.startAddr,
      (fj 190425 (by decide)).trans ready.depth,(fj 190365 (by decide)).trans ready.leaves,radix,
      (rr 190495 (by decide)).trans ready.cx,(rr 190496 (by decide)).trans ready.cy,?_,?_⟩
    · rw [fj 31 (by decide)];exact ready.room
    · rw [fm];exact ready.stored
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ loc hb chk,halted_sequence _ _ _ hf,by omega,flag,bin,same,fm,ok.relocated _,fj,rr⟩
end NLARootBatch.MomentGeometry
end
