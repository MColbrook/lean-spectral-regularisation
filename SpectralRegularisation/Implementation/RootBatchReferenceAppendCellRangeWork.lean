module

public import SpectralRegularisation.Implementation.RootBatchReferenceAppendCellLabelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode

def setLabelRange:List Assignment:=[.literal 190488 0,.sub 180012 190360 190436,.add 190487 31 190488,.add 31 31 180012]
def appendCellLabels:=sequenceProgram (program setLabelRange) (countedGroups appendLabel)
theorem append_cell_labels (a:MachineState) (pc:a.pc=0)
    (room:a.indices 114352+3*a.indices 190360≤a.indices 31) (ordered:a.indices 190436≤a.indices 190360):
    let l:=a.indices 190436
    let u:=a.indices 190360
    let out:=a.indices 31
    ∃ t f,execute appendCellLabels t a=some f ∧ Halted appendCellLabels f ∧ t≤11*(u-l)+9 ∧
      f.indices 31=out+(u-l) ∧ f.indices 190487=out ∧
      (∀ j,j<u-l → f.memory (out+j)=a.memory (a.indices 114352+3*(l+j)+2)) ∧
      (∀ z,z<out ∨ out+(u-l)≤z → f.memory z=a.memory z) ∧
      (∀ k,k∉[31,180012,181220,183048,190485,190486,190487,190488] → f.indices k=a.indices k) ∧
      ∀ k,k≠190486 → f.registers k=a.registers k:=by
  intro l u out
  obtain ⟨setup,hp,_⟩:=program_correct setLabelRange a pc
  let b:={run setLabelRange a with pc:=0}
  have n:b.indices 180012=u-l:=by simp [b,setLabelRange,run,applyAssignment,destination,value,u,l]
  have dest:b.indices 190487=out:=by simp [b,setLabelRange,run,applyAssignment,destination,value,out]
  have ff:b.indices 31=out+(u-l):=by simp [b,setLabelRange,run,applyAssignment,destination,value,out,u,l]
  have ix(k:ℕ)(good:k∉[31,180012,190487,190488]):b.indices k=a.indices k:=by
    simp at good;simp [b,setLabelRange,run,applyAssignment,destination,value,Function.update_apply,good]
  have bm:b.memory=a.memory:=run_memory _ _
  have br:b.registers=a.registers:=run_reals _ _
  have init:LabelPrefix l (a.indices 114352) out b 0 (groupStart b):=by
    refine ⟨by intro j hj;omega,?_,?_,?_⟩
    · intro y _;exact congrFun (run_memory groupSetup b) y
    · intro k ok;have p:k≠181220:=by intro eq;subst k;exact ok (by decide)
      have q:k≠183048:=by intro eq;subst k;exact ok (by decide)
      simp [groupStart,groupSetup,run,applyAssignment,destination,value,Function.update_apply,p,q]
    · intro k _;exact congrFun (run_reals groupSetup b) k
  have live:a.indices 114352+3*(l+(u-l))≤out:=by dsimp [l,u,out];omega
  have step:=label_append_step l (u-l) (a.indices 114352) out b (ix 190436 (by decide)) (ix 114352 (by decide)) dest live
  obtain ⟨times,g,_,_,_,history,body,hg,cost⟩:=execute_counted_groups _ (u-l) _ _ step b rfl n init
  obtain ⟨words,away,hi,hr⟩:=history
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ setup hp body,halted_sequence _ _ _ hg,?_,
    (hi 31 (by decide)).trans ff,(hi 190487 (by decide)).trans dest,?_,?_,?_,?_⟩
  · simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at cost
    change 4+1+(times.sum+2*(u-l)+4)≤_;omega
  · intro j jt;exact (words j jt).trans (congrFun bm _)
  · intro z range;exact (away z range).trans (congrFun bm z)
  · intro k g0
    have q1:k∉labelChanges:=by intro yes;apply g0;simp [labelChanges] at *;tauto
    have q2:k∉[31,180012,190487,190488]:=by intro yes;apply g0;simp at *;tauto
    exact (hi k q1).trans (ix k q2)
  · intro k ok;exact (hr k ok).trans (congrFun br k)
end NLARootBatch.MomentGeometry
end
