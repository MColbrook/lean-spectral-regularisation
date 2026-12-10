module

public import SpectralRegularisation.Implementation.RootBatchReferenceStoredSpatialLevelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

def routeLevelAddress:List Assignment:=[.literal 190488 0,.mul 190489 190345 190492,.add 190489 190491 190489,
  .literal 190459 6,.mul 190459 190459 190490,.add 190362 190489 190459,.add 180012 190425 190488]
def selectLevelBank:Program:=[.read 190459 190362 1,.literal 190460 0 2,.branchEQ 190459 190460 3 5,
  .indexLiteral 190459 0 4,.indexAdd 114352 190489 190459 8,.indexLiteral 190459 3 6,
  .indexMul 190459 190459 190490 7,.indexAdd 114352 190489 190459 8,.halt]
def reopenedLevelBank (s:MachineState) (one:Bool):MachineState:=
  let m:=s.indices 190490
  let b:=s.indices 190489
  let off:=if one then 3*m else 0
  let ix:=if one then Function.update (Function.update s.indices 190459 3) 190459 off else Function.update s.indices 190459 0
  {s with pc:=8,indices:=Function.update ix 114352 (b+off),registers:=Function.update (Function.update s.registers 190459 (s.memory (s.indices 190362))) 190460 0}
def reopenSpatialLevel:=sequenceProgram (program routeLevelAddress) selectLevelBank

theorem reopen_spatial_level {n:ℕ} (x:Fin n→ℂ) (h start:ℕ) (a:MachineState) (pc:a.pc=0)
    (dim:a.indices 190490=n) (level:a.indices 190345=h) (stride:a.indices 190492=levelStorageWords n)
    (base:a.indices 190491=start) (depth:a.indices 190425=Nat.clog 2 (n+1))
    (stored:StoredSpatialLevel x h (start+h*levelStorageWords n) a.memory):
    let B:=start+h*levelStorageWords n
    ∃ t f,execute reopenSpatialLevel t a=some f ∧ Halted reopenSpatialLevel f ∧ t≤14 ∧ f.memory=a.memory ∧
      f.indices 190362=levelHeapBase B n ∧ f.indices 114352=levelSortedBase B n a.memory ∧
      f.indices 180012=Nat.clog 2 (n+1) ∧
      (∀ k,k∉[190488,190489,190459,190362,180012,114352] → f.indices k=a.indices k) ∧
      ∀ k,k≠190459 → k≠190460 → f.registers k=a.registers k:=by
  intro B
  obtain ⟨prep,hp,_⟩:=program_correct routeLevelAddress a pc
  let b:={run routeLevelAddress a with pc:=0}
  have atB:b.indices 190489=B:=by simp [B,b,routeLevelAddress,run,applyAssignment,destination,value,level,stride,base]
  have atHeap:b.indices 190362=levelHeapBase B n:=by simp [B,b,routeLevelAddress,levelHeapBase,run,applyAssignment,destination,value,level,stride,base,dim]
  have cnt:b.indices 180012=Nat.clog 2 (n+1):=by simp [b,routeLevelAddress,run,applyAssignment,destination,value,depth]
  have m:b.indices 190490=n:=by simpa [b,routeLevelAddress,run,applyAssignment,destination,value] using dim
  have bm:b.memory=a.memory:=run_memory _ _
  have bs:b.registers=a.registers:=run_reals _ _
  have guard(k:ℕ)(ok:k∉[190488,190489,190459,190362,180012,114352]):b.indices k=a.indices k:=by
    simp at ok;simp [b,routeLevelAddress,run,applyAssignment,destination,value,Function.update_apply,ok]
  have result:∃ u g,execute selectLevelBank u b=some g ∧ Halted selectLevelBank g ∧ u≤6 ∧ g.memory=b.memory ∧
      g.indices 114352=levelSortedBase B n a.memory ∧ (∀ k,k≠190459 → k≠114352 → g.indices k=b.indices k) ∧
      ∀ k,k≠190459 → k≠190460 → g.registers k=b.registers k:=by
    have tags:a.memory (levelHeapBase B n)=0 ∨ a.memory (levelHeapBase B n)=1:=stored.tag
    rcases tags with zero|one
    · have z:b.memory (b.indices 190362)=0:=by rw [atHeap,bm];exact zero
      refine ⟨5,reopenedLevelBank b false,?_,rfl,by decide,rfl,?_,?_,?_⟩
      · simp [execute,step,selectLevelBank,reopenedLevelBank,show b.pc=0 from rfl,z,Function.update_apply]
      · simp [reopenedLevelBank,levelSortedBase,atB,zero]
      · intro k h1 h2;simp [reopenedLevelBank,Function.update_apply,h1,h2]
      · intro k h1 h2;simp [reopenedLevelBank,Function.update_apply,h1,h2]
    · have z:b.memory (b.indices 190362)=1:=by rw [atHeap,bm];exact one
      refine ⟨6,reopenedLevelBank b true,?_,rfl,le_rfl,rfl,?_,?_,?_⟩
      · simp [execute,step,selectLevelBank,reopenedLevelBank,show b.pc=0 from rfl,z,Function.update_apply]
      · simp [reopenedLevelBank,levelSortedBase,atB,m,one]
      · intro k h1 h2;simp [reopenedLevelBank,Function.update_apply,h1,h2]
      · intro k h1 h2;simp [reopenedLevelBank,Function.update_apply,h1,h2]
  obtain ⟨u,g,ex,hg,cost,gm,read,gi,gr⟩:=result
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep hp ex,halted_sequence _ _ _ hg,?_,gm.trans bm,
    (gi 190362 (by decide) (by decide)).trans atHeap,read,(gi 180012 (by decide) (by decide)).trans cnt,?_,?_⟩
  · change 7+1+u≤_;omega
  · intro k good;exact (gi k (by intro e;subst k;exact good (by decide)) (by intro e;subst k;exact good (by decide))).trans (guard _ good)
  · intro k h1 h2;exact (gr k h1 h2).trans (congrFun bs k)
end NLARootBatch.MomentGeometry
end
