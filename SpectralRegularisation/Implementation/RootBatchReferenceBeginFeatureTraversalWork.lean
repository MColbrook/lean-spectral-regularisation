module

public import SpectralRegularisation.Implementation.RootBatchReferenceFeatureSlabAddressWork
public import SpectralRegularisation.Implementation.RootBatchReferenceMaterializeSpatialLevelsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def startFeatureCounters:List Assignment:=[.literal 190345 0,.literal 190521 0,.add 190522 190490 190521,.literal 192305 1,.add 190524 190302 192305]
def beginFeatureTraversal (side:Bool):=sequenceProgram (program (reserveFeatureSlab side)) (sequenceProgram (program startFeatureCounters) tableRadixOne)
def beginFI(q:ℕ):Prop:=q∉[31,192300,192301,192302,192303,192304,192305,190345,190521,190522,190524]
instance(q:ℕ):Decidable (beginFI q):=inferInstanceAs (Decidable (_∉(_ : List ℕ)))
theorem start_feature_counters (a:MachineState):
    let f:=run startFeatureCounters a
    f.indices 190345=0 ∧ f.indices 190521=0 ∧ f.indices 190522=a.indices 190490 ∧ f.indices 190524=a.indices 190302+1 ∧
    ∀ q,q∉[190345,190521,190522,192305,190524] → f.indices q=a.indices q:=by
  intro f;refine ⟨?_,?_,?_,?_,?_⟩ <;> first | (intro q safe;simp at safe;simp [f,startFeatureCounters,run,applyAssignment,value,destination,Function.update_apply,safe]) |
    simp [f,startFeatureCounters,run,applyAssignment,value,destination]
theorem begin_feature_traversal (side:Bool) (a:MachineState)(pc:a.pc=0):
    let q:=a.indices (savedLowRank side)*a.indices 190379
    let E:=a.indices 31+featureSlabSize (a.indices 190302) (a.indices 190490) q
    ∃ f,execute (beginFeatureTraversal side) 19 a=some f ∧ Halted (beginFeatureTraversal side) f ∧
      f.indices 192300=a.indices 31 ∧ f.indices 192301=E ∧ f.indices 192302=q ∧ f.indices 31=E ∧
      f.indices 190345=0 ∧ f.indices 190521=0 ∧ f.indices 190522=a.indices 190490 ∧ f.indices 190524=a.indices 190302+1 ∧
      f.registers 190368=1 ∧ f.memory=a.memory ∧ (∀ q,beginFI q → f.indices q=a.indices q) ∧ ∀ q,q≠190368 → f.registers q=a.registers q:=by
  intro q E
  obtain ⟨res,hr,_⟩:=program_correct (reserveFeatureSlab side) a pc
  let b:MachineState:={run (reserveFeatureSlab side) a with pc:=0}
  obtain ⟨slab,limit,stride,fr,bi⟩:=reserve_feature_slab side a
  obtain ⟨init,hi,_⟩:=program_correct startFeatureCounters b rfl
  let e:MachineState:={run startFeatureCounters b with pc:=0}
  obtain ⟨h,j,k,levels,ii⟩:=start_feature_counters b
  let g:MachineState:={e with pc:=1,registers:=Function.update e.registers 190368 1}
  have one:execute tableRadixOne 1 e=some g:=by simp [tableRadixOne,execute,step,show e.pc=0 from rfl,g]
  have stop:Halted tableRadixOne g:=rfl
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ res hr (execute_sequence _ _ _ _ _ _ _ init hi one),halted_sequence _ _ _ (halted_sequence _ _ _ stop),
    (ii 192300 (by decide)).trans slab,(ii 192301 (by decide)).trans limit,(ii 192302 (by decide)).trans stride,(ii 31 (by decide)).trans fr,
    h,j,k.trans (bi 190490 (by decide)),levels.trans (congrArg (·+1) (bi 190302 (by decide))),by simp [g,relocateState],
    (run_memory startFeatureCounters b).trans (run_memory (reserveFeatureSlab side) a),?_,?_⟩
  · intro t safe;simp [beginFI] at safe
    exact (ii t (by simp;tauto)).trans (bi t (by simp;tauto))
  · intro t ne;change g.registers t=a.registers t
    simp only [g,Function.update_of_ne ne];exact (congrFun (run_reals startFeatureCounters b) t).trans (congrFun (run_reals (reserveFeatureSlab side) a) t)
end NLARootBatch.MomentGeometry
end
