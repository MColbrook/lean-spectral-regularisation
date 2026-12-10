module

public import SpectralRegularisation.Implementation.RootBatchReferenceWindowOffsetWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCollectAnyCellWork
public import SpectralRegularisation.Implementation.RootBatchReferenceReopenSpatialLevelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def selectWindowOffset (K:ℕ) (o:Offset K):Program :=
  sequenceProgram (setOffset K o) (sequenceProgram makeLookupCode reopenSpatialLevel)
def appendWindowOffset (K:ℕ) (o:Offset K):Program :=
  sequenceProgram (selectWindowOffset K o) collectOccupiedCell

structure WindowReady {n:ℕ} (x:Fin n→ℂ) (h start:ℕ) (I:GridKey) (a:MachineState):Prop where
  dimension:a.indices 190490=n
  level:a.indices 190345=h
  stride:a.indices 190492=levelStorageWords n
  startAddr:a.indices 190491=start
  depth:a.indices 190425=Nat.clog 2 (n+1)
  leaves:a.indices 190365=2^Nat.clog 2 (n+1)
  radix:a.registers 190368=(2:ℝ)^h
  cx:a.registers 190495=(I.1:ℝ)
  cy:a.registers 190496=(I.2:ℝ)
  room:start+h*levelStorageWords n+levelStorageWords n≤a.indices 31
  stored:StoredSpatialLevel x h (start+h*levelStorageWords n) a.memory

def lookupIndexChanges:List ℕ:=[190493,190494,190488,190489,190459,190362,180012,114352]
def lookupRealChanges:List ℕ:=[190440,190441,190493,190361,190459,190460]

theorem select_window_offset {n:ℕ} (x:Fin n→ℂ) (h start K:ℕ) (I:GridKey) (o:Offset K)
    (a:MachineState) (pc:a.pc=0) (ready:WindowReady x h start I a):
    let B:=start+h*levelStorageWords n
    ∃ t f, execute (selectWindowOffset K o) t a=some f ∧ Halted (selectWindowOffset K o) f ∧ t≤32 ∧
      f.memory=a.memory ∧ f.indices 190362=levelHeapBase B n ∧ f.indices 114352=levelSortedBase B n a.memory ∧
      f.indices 180012=Nat.clog 2 (n+1) ∧ f.registers 190361=(lookupCode h (offsetCell K I o):ℝ) ∧
      (∀ k,k∉lookupIndexChanges → f.indices k=a.indices k) ∧
      ∀ k,k∉lookupRealChanges → f.registers k=a.registers k:=by
  intro B
  obtain ⟨b,off,ho,xx,yy,bi,bm,br⟩:=set_offset K o I a pc ready.cx ready.cy
  let c:={b with pc:=0}
  obtain ⟨u,g,code,hg,uc,key,gm,gi,gr⟩:=make_lookup_code c rfl (offsetCell K I o) h
    ((br 190368 (by decide) (by decide)).trans ready.radix) xx yy
  let e:={g with pc:=0}
  have em:e.memory=a.memory:=gm.trans bm
  have idx(k:ℕ)(q:k≠190493)(r:k≠190494):e.indices k=a.indices k:=(gi k q r).trans (congrFun bi k)
  have stored:StoredSpatialLevel x h B e.memory:=by rw [em];exact ready.stored
  obtain ⟨v,f,op,hf,vc,fm,heap,bank,count,fi,fr⟩:=reopen_spatial_level x h start e rfl
    ((idx 190490 (by decide) (by decide)).trans ready.dimension) ((idx 190345 (by decide) (by decide)).trans ready.level)
    ((idx 190492 (by decide) (by decide)).trans ready.stride) ((idx 190491 (by decide) (by decide)).trans ready.startAddr)
    ((idx 190425 (by decide) (by decide)).trans ready.depth) stored
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ off ho (execute_sequence _ _ _ _ _ _ _ code hg op),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,fm.trans em,heap,?_,count,(fr 190361 (by decide) (by decide)).trans key,?_,?_⟩
  · change 4+1+(u+1+v)≤_;omega
  · change f.indices 114352=levelSortedBase (start+h*levelStorageWords n) n a.memory
    rw [←em];exact bank
  · intro k ok;simp [lookupIndexChanges] at ok
    exact (fi k (by simp;tauto)).trans (idx k (by tauto) (by tauto))
  · intro k ok;simp [lookupRealChanges] at ok
    exact (fr k (by tauto) (by tauto)).trans ((gr k (by tauto) (by tauto)).trans (br k (by tauto) (by tauto)))

theorem stored_sorted_span (base n:ℕ) (mem:ℕ→ℝ):levelSortedBase base n mem+3*n≤base+levelStorageWords n:=by
  unfold levelSortedBase levelStorageWords;split <;> omega

end NLARootBatch.MomentGeometry
end
