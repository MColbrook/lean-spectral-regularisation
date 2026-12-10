module

public import SpectralRegularisation.Implementation.RootBatchReferenceAllSpatialLevelsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 11000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode
def tableStageNatural:List Assignment:=[.literal 190511 0,.literal 190512 1,.add 190491 31 190511,
  .sub 190490 180000 185150,.add 180012 190302 190512]
def tableRadixOne:Program:=[.literal 190368 1 1,.halt]
def initializeSpatialLevels:=sequenceProgram (program tableStageNatural) tableRadixOne
def materializeSpatialLevels:=sequenceProgram initializeSpatialLevels (countedGroups spatialRound)

theorem initialize_spatial_levels (a:MachineState) (pc:a.pc=0):
    ∃ f,execute initializeSpatialLevels 7 a=some f ∧ Halted initializeSpatialLevels f ∧
      f.indices 190491=a.indices 31 ∧ f.indices 190490=a.indices 180000-a.indices 185150 ∧
      f.indices 180012=a.indices 190302+1 ∧ f.registers 190368=1 ∧ f.memory=a.memory ∧
      (∀ k,k∉[190511,190512,190491,190490,180012] → f.indices k=a.indices k) ∧
      ∀ k,k≠190368 → f.registers k=a.registers k:=by
  obtain ⟨p,h,_⟩:=program_correct tableStageNatural a pc
  let b:={run tableStageNatural a with pc:=0}
  let f:={b with pc:=1,registers:=Function.update b.registers 190368 1}
  have ex:execute tableRadixOne 1 b=some f:=by simp [tableRadixOne,execute,step,show b.pc=0 from rfl,f]
  have hf:Halted tableRadixOne f:=rfl
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ p h ex,halted_sequence _ _ _ hf,?_,?_,?_,?_,rfl,?_,?_⟩
  all_goals first | (intro k g;simp at g;simp [f,b,relocateState,tableStageNatural,run,applyAssignment,destination,value,Function.update_apply,g]) |
    simp [f,b,relocateState,tableStageNatural,run,applyAssignment,destination,value]

theorem materialize_spatial_levels (n d T:ℕ) (x:Fin (n-d)→ℂ) (a:MachineState) (pc:a.pc=0)
    (dim:a.indices 180000=n) (cut:a.indices 185150=d) (depth:a.indices 190302=T)
    (room:a.indices 190340+(n-d)*pathSize T≤a.indices 31) (paths:∀ i,PathWords x T (a.indices 190340) a.memory i):
    let B:=a.indices 31
    let W:=levelStorageWords (n-d)
    ∃ t f,execute materializeSpatialLevels t a=some f ∧ Halted materializeSpatialLevels f ∧
      t≤(T+1)*(200*(n-d+1)*(Nat.clog 2 (n-d+1)+1)+14)+12 ∧
      f.indices 31=B+(T+1)*W ∧ f.indices 190490=n-d ∧ f.indices 190491=B ∧
      (∀ h,h≤T → StoredSpatialLevel x h (B+h*W) f.memory) ∧
      (∀ z,z<B ∨ B+(T+1)*W≤z → f.memory z=a.memory z) ∧
      (∀ k,spatialRoundIndexKept k → k∉[190511,190512,190491,190490,180012] → f.indices k=a.indices k) ∧
      ∀ k,spatialRoundRealKept k → f.registers k=a.registers k:=by
  intro B W
  obtain ⟨b,prep,hb,bstart,bsize,count,one,mem,ix,re⟩:=initialize_spatial_levels a pc
  let e:={b with pc:=0}
  have m:e.indices 190490=n-d:=by rw [←dim,←cut];exact bsize
  have ef:e.indices 31=B:=ix 31 (by decide)
  have ptr:e.indices 190340=a.indices 190340:=ix 190340 (by decide)
  have em:e.memory=a.memory:=mem
  obtain ⟨u,f,run,hf,cost,front,tab,frame,fi,fr⟩:=build_spatial_levels n d T x e rfl
    ((ix 180000 (by decide)).trans dim) ((ix 185150 (by decide)).trans cut) ((ix 190302 (by decide)).trans depth)
    (count.trans (by rw [depth])) one (by rw [ptr,ef];exact room) (by rw [ptr,em];exact paths)
  rw [ef] at front tab frame
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep hb run,halted_sequence _ _ _ hf,by omega,front,
    (fi 190490 (by decide)).trans m,(fi 190491 (by decide)).trans bstart,tab,
    fun z hit=>(frame z hit).trans (congrFun em z),fun k h g=>(fi k h).trans (ix k g),?_⟩
  intro k keep;exact (fr k keep).trans (re k (by intro eq;subst k;exact keep.2.2 (by decide)))
end NLARootBatch.MomentGeometry
end
