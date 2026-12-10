module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetLevelWindowWork
public import SpectralRegularisation.Implementation.RootBatchReferenceGatherWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLABalancedRecoveryStageSequence
structure TargetLevel {k:ℕ}(x:Fin k→ℂ)(z:ℂ)(T h start:ℕ)(a:MachineState):Prop where
  dimension:a.indices 190490=k
  level:a.indices 190345=h
  maxDepth:a.indices 190302=T
  stride:a.indices 190492=levelStorageWords k
  startAddr:a.indices 190491=start
  depth:a.indices 190425=Nat.clog 2 (k+1)
  leaves:a.indices 190365=2^Nat.clog 2 (k+1)
  radix:a.registers 190368=(2:ℝ)^h
  room:start+h*levelStorageWords k+levelStorageWords k≤a.indices 31
  stored:StoredSpatialLevel x h (start+h*levelStorageWords k) a.memory
  keyX:a.memory (a.indices 193210+h)=((sourceKey (cellWidth h) z).1:ℝ)
  keyY:a.memory (a.indices 193210+(T+1)+h)=((sourceKey (cellWidth h) z).2:ℝ)
  point:pointAt a=z
def levelCandidateRecords:=sequenceProgram loadTargetLevel (recordsForOffsets 20 (listStencil 20))
theorem acquire_level_records {k T h:ℕ}(x:Fin k→ℂ)(z:ℂ)(start:ℕ)(a:MachineState)(pc:a.pc=0)
    (scene:TargetLevel x z T h start a)(rad:∀ i,‖x i‖≤2)(table:OrdinalBank k a)
    (fit:h≤T)(span:a.indices 190340+k*pathSize T≤a.indices 31)(paths:∀ i,PathWords x T (a.indices 190340) a.memory i):
    ∃ t f,execute levelCandidateRecords t a=some f ∧ Halted levelCandidateRecords f ∧
      t≤1681*(27*Nat.clog 2 (k+1)+202)+8 ∧ f.indices 31=a.indices 31+4*1681 ∧
      (∀ j (hj:j<(listStencil 20).length),StoredCandidate x z T h (offsetCell 20 (sourceKey (cellWidth h) z) (listStencil 20)[j]) (a.indices 31+4*j) f.memory) ∧
      (∀ y,y<a.indices 31 ∨ a.indices 31+4*1681≤y → f.memory y=a.memory y) ∧
      (∀ i,recordKept i → i < 193216 ∨ 193218 < i → f.indices i=a.indices i) ∧
      ∀ i,recordRealKept i → i≠190495 → i≠190496 → f.registers i=a.registers i:=by
  obtain ⟨b,load,hb,ready,bm,bi,br⟩:=load_target_level x z h T start a pc scene.dimension scene.level scene.maxDepth
    scene.stride scene.startAddr scene.depth scene.leaves scene.radix scene.room scene.stored scene.keyX scene.keyY
  let c:MachineState:={b with pc:=0}
  have top:c.indices 31=a.indices 31:=bi _ (by decide)
  have tree:c.indices 190340=a.indices 190340:=bi _ (by decide)
  have pt:pointAt c=z:=by rw [←scene.point];exact Complex.ext (br _ (by decide) (by decide)) (br _ (by decide) (by decide))
  have oi:c.indices 190544=a.indices 190544:=bi _ (by decide)
  have tab:OrdinalBank k c:=by
    constructor
    · change _≤c.indices 31;rw [top,oi];exact table.bound
    · change _;rw [show c.memory=a.memory from bm,oi];exact table.words
  obtain ⟨t,f,run,hf,charge,endM,records,_,_,mem,ix,re⟩:=target_offset_records x z 20 start
    (sourceKey (cellWidth h) z) (listStencil 20) c rfl rad (ready.at_pc 0) tab
    ((bi _ (by decide)).trans scene.maxDepth) fit (by rw [tree,top];exact span)
    (by intro i;rw [tree,show c.memory=a.memory from bm];exact paths i) pt
  have length:(listStencil 20).length=1681:=(list_stencil 20).2.2
  rw [length] at charge endM mem;rw [top] at endM records mem
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ load hb run,halted_sequence _ _ _ hf,by omega,endM,records,
    fun y outside=>(mem y outside).trans (congrFun bm y),fun i safe below=>(ix i safe).trans (bi i below),
    fun i safe out bot=>(re i safe).trans (br i out bot)⟩
end NLARootBatch.LocalTarget
end
