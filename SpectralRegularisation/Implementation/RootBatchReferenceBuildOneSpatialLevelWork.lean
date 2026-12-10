module

public import SpectralRegularisation.Implementation.RootBatchReferenceCloseSpatialLevelWork
public import SpectralRegularisation.Implementation.RootBatchReferenceStageSortedLevelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def buildOneSpatialLevel:=sequenceProgram stageSortedLevel (sequenceProgram buildSortedIndex closeSpatialLevel)
def spatialBuildKeeps (j:ℕ):Prop:=j∉rowStageChanges ∧ j∉recordWriterChanges ∧
  (j<114320 ∨ 114373≤j) ∧ j∉heapAllocationChanges ∧ j∉cellHeapChanges ∧ j≠114311 ∧ j≠190459

theorem build_one_spatial_level (n d T h:ℕ) (x:Fin (n-d)→ℂ) (a:MachineState) (pc:a.pc=0)
    (dim:a.indices 180000=n) (cut:a.indices 185150=d) (depth:a.indices 190302=T) (level:a.indices 190345=h)
    (radix:a.registers 190368=(2:ℝ)^h) (fit:h≤T)
    (bound:a.indices 190340+(n-d)*pathSize T≤a.indices 31) (paths:∀ i,PathWords x T (a.indices 190340) a.memory i):
    let m:=n-d
    let H:=Nat.clog 2 (m+1)
    let B:=a.indices 31
    ∃ t f,execute buildOneSpatialLevel t a=some f ∧ Halted buildOneSpatialLevel f ∧
      t≤200*(m+1)*(H+1) ∧ f.indices 31=B+levelStorageWords m ∧
      StoredSpatialLevel x h B f.memory ∧ (∀ y,y<B ∨ B+levelStorageWords m≤y → f.memory y=a.memory y) ∧
      (∀ j,spatialBuildKeeps j → f.indices j=a.indices j) ∧
      ∀ j,6≤j → (j<190347 ∨ 190349<j) → j∉[190371,190374,190375,190460] → f.registers j=a.registers j:=by
  intro m H B
  obtain ⟨u,b,st,hb,up,rows,sides,n0,bf,bm,bi,br⟩:=stage_sorted_level n d T h x a pc dim cut depth level fit bound paths
  let c:={b with pc:=0}
  have room:c.indices 114352+3*m≤c.indices 31:=by change b.indices 114352+3*m≤b.indices 31;omega
  have R:c.registers 190368=(2:ℝ)^h:=(br 190368 (by decide) (by decide)).trans radix
  obtain ⟨v,g,idx,hg,vp,_,_,gb,top,ptr,sorted,trees,gm,gi,gr⟩:=build_sorted_index x h c rfl n0 R rows room
  let e:={g with pc:=0}
  have heap:e.indices 190362=levelHeapBase B m:=gb.trans bf
  have dimE:e.indices 114310=m:=(gi 114310 (by decide) (by decide)).trans n0
  have sideE:e.indices 114352=B ∨ e.indices 114352=B+3*m:=by change g.indices 114352=_ ∨ _;rw [ptr];exact sides
  have t0:HeapKeys H (levelHeapBase B m) (paddedCellKeys x h) e.memory:=by
    change HeapKeys H (levelHeapBase B m) _ g.memory
    change HeapKeys H (b.indices 31) _ g.memory at trees;rw [bf] at trees;exact trees
  obtain ⟨f,tag,hf,evidence,mem,fi,fr⟩:=close_spatial_level x h B e rfl dimE heap sideE sorted t0
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ st hb (execute_sequence _ _ _ _ _ _ _ idx hg tag),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,?_,evidence,?_,?_,?_⟩
  · change u+1+(v+1+7)≤_
    change u≤Nat.clog 2 m*(64*m+7)+19*m+26 at up
    change v≤4*H+24*2^H+30 at vp
    have cap:= (padded_leaf_count m).2
    change 2^H≤2*(m+1) at cap
    have mono:Nat.clog 2 m≤H:=Nat.clog_mono_right 2 (Nat.le_succ m)
    have prod:=Nat.mul_le_mul_right (64*m+7) mono
    nlinarith
  · change f.indices 31=B+levelStorageWords m
    rw [fi 31 (by decide) (by decide)]
    change g.indices 31=_;rw [top];change b.indices 31+2*2^H=_;rw [bf];simp [B,m,H,levelStorageWords,Nat.add_assoc]
  · intro y safe;change f.memory y=a.memory y
    have outer:y<B ∨ B+(6*m+2*2^H)≤y:=safe
    have pos:0<(2:ℕ)^H:=by positivity
    rw [mem y (by unfold levelHeapBase;omega)]
    change g.memory y=a.memory y
    have cut0:c.indices 31=B+6*m:=bf
    rw [gm y (by change y<c.indices 31 ∨ c.indices 31+2*2^H≤y;rw [cut0];omega)]
    exact bm y (by omega)
  · intro j safe;obtain ⟨q0,q1,q2,q3,q4,q5,q6⟩:=safe
    exact (fi j q5 q6).trans ((gi j q3 q4).trans (bi j q0 q1 q2))
  · intro j ok out good
    have below:j≠190460:=by intro eq;subst j;exact good (by decide)
    have g2:j∉[190371,190374,190375]:=by simp at *;tauto
    exact (fr j below).trans ((gr j g2).trans (br j ok out))
end NLARootBatch.MomentGeometry
end
