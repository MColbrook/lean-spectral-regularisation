module

public import SpectralRegularisation.Implementation.RootBatchReferencePairScheduleAddressesWork
public import SpectralRegularisation.Implementation.RootBatchReferenceBeginFeatureTraversalWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 19000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def beginPairSchedule:=sequenceProgram (program reservePairSchedule) (sequenceProgram (program startFeatureCounters) tableRadixOne)
def beginSI(q:ℕ):Prop:=q∉[31,191520,191521,191522,191523,191528,191529,190345,190521,190522,192305,190524]
instance(q:ℕ):Decidable (beginSI q):=inferInstanceAs (Decidable (_∉(_ : List ℕ)))
theorem begin_pair_schedule (a:MachineState)(pc:a.pc=0):
    let T:=a.indices 190302
    let k:=a.indices 190490
    let E:=pairScheduleEnd (a.indices 31) T k
    ∃ f,execute beginPairSchedule 17 a=some f ∧ Halted beginPairSchedule f ∧
      f.indices 191520=a.indices 31 ∧ f.indices 191521=E ∧ f.indices 191522=(T+1)*k ∧ f.indices 31=E ∧
      f.indices 190345=0 ∧ f.indices 190521=0 ∧ f.indices 190522=k ∧ f.indices 190524=T+1 ∧ f.registers 190368=1 ∧
      f.memory=a.memory ∧ (∀ j,beginSI j → f.indices j=a.indices j) ∧ ∀ j,j≠190368 → f.registers j=a.registers j:=by
  intro T k E
  obtain ⟨res,hr,_⟩:=program_correct reservePairSchedule a pc
  let b:MachineState:={run reservePairSchedule a with pc:=0}
  obtain ⟨slab,limit,fr,stride,bi⟩:=reserve_pair_schedule a
  obtain ⟨init,hi,_⟩:=program_correct startFeatureCounters b rfl
  let e:MachineState:={run startFeatureCounters b with pc:=0}
  obtain ⟨h,j,count,levels,ii⟩:=start_feature_counters b
  let g:MachineState:={e with pc:=1,registers:=Function.update e.registers 190368 1}
  have one:execute tableRadixOne 1 e=some g:=by simp [tableRadixOne,execute,step,show e.pc=0 from rfl,g]
  have stop:Halted tableRadixOne g:=rfl
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ res hr (execute_sequence _ _ _ _ _ _ _ init hi one),halted_sequence _ _ _ (halted_sequence _ _ _ stop),
    (ii 191520 (by decide)).trans slab,(ii 191521 (by decide)).trans limit,(ii 191522 (by decide)).trans stride,(ii 31 (by decide)).trans fr,
    h,j,count.trans (bi 190490 (by decide)),levels.trans (congrArg (·+1) (bi 190302 (by decide))),by simp [g,relocateState],
    (run_memory startFeatureCounters b).trans (run_memory reservePairSchedule a),?_,?_⟩
  · intro t safe;simp [beginSI] at safe;exact (ii t (by simp;tauto)).trans (bi t (by simp;tauto))
  · intro t ne;change g.registers t=a.registers t
    simp only [g,Function.update_of_ne ne];exact (congrFun (run_reals startFeatureCounters b) t).trans (congrFun (run_reals reservePairSchedule a) t)
end NLARootBatch.MomentGeometry
end
