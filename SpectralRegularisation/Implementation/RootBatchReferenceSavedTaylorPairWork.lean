module

public import SpectralRegularisation.Implementation.RootBatchReferenceTaylorDataLoadWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

def savedLowRank (side:Bool):ℕ:=if side then 187440 else 187430
def useSavedLowFamily (side:Bool):List Assignment:=[
  .literal 190479 0,.add 132853 (savedLowRank side) 190479,.add 132854 (savedLowRank side+1) 190479,
  .add 181231 (savedLowRank side+3) 190479,.add 184205 (savedLowRank side+4) 190479,.add 190450 113707 190479]
def orientLoadedNode (left target:Bool):Program:=
  if left && target then [.literal 190419 (-1) 1,.mul 190411 190411 190419 2,.halt] else [.halt]
def loadSavedTaylorPair (left target:Bool):Program:=sequenceProgram (program (useSavedLowFamily left))
  (sequenceProgram (loadTaylorData target) (orientLoadedNode left target))

theorem orient_loaded_node (left target:Bool) (a:MachineState) (pc:a.pc=0):
    ∃ t f,execute (orientLoadedNode left target) t a=some f ∧ Halted (orientLoadedNode left target) f ∧ t≤2 ∧
      pointAt f=(if left && target then star (pointAt a) else pointAt a) ∧ termAt f=termAt a ∧
      f.memory=a.memory ∧ f.indices=a.indices ∧ ∀ k,k≠190411 → k≠190419 → f.registers k=a.registers k:=by
  cases left <;> cases target
  · exact ⟨0,a,rfl,by simp [orientLoadedNode,Halted,pc],by decide,rfl,rfl,rfl,rfl,fun _ _ _=>rfl⟩
  · exact ⟨0,a,rfl,by simp [orientLoadedNode,Halted,pc],by decide,rfl,rfl,rfl,rfl,fun _ _ _=>rfl⟩
  · exact ⟨0,a,rfl,by simp [orientLoadedNode,Halted,pc],by decide,rfl,rfl,rfl,rfl,fun _ _ _=>rfl⟩
  · let f:={a with pc:=2,registers:=Function.update (Function.update a.registers 190419 (-1)) 190411 (a.registers 190411*(-1))}
    refine ⟨2,f,?_,rfl,le_rfl,?_,?_,rfl,rfl,?_⟩
    · simp [execute,step,orientLoadedNode,f,pc,Function.update_apply]
    · apply Complex.ext <;> simp [pointAt,f]
    · rfl
    · intro k q r;simp [f,Function.update_apply,q,r]

theorem load_saved_taylor_pair (left target:Bool) (a:MachineState) (pc:a.pc=0):
    let s:=savedLowRank left
    let ix:=if target then a.indices 190453 else a.indices 190452
    let polePtr:=if target then a.indices 113707 else a.indices (s+3)
    let terms:=if target then a.indices (s+4) else a.indices (s+1)
    let ord:=if target then a.indices 190451*a.indices 180000+a.indices 190453
      else a.indices 190452*a.indices s+a.indices 190451
    let node:=NLAPolynomialDegree.readComplex a.memory polePtr ix
    ∃ t f,execute (loadSavedTaylorPair left target) t a=some f ∧ Halted (loadSavedTaylorPair left target) f ∧ t≤25 ∧
      pointAt f=(if left && target then star node else node) ∧
      termAt f=NLAPolynomialDegree.readComplex a.memory terms ord ∧ f.memory=a.memory ∧
      (∀ k,k∉[190479,132853,132854,181231,184205,190450,190455,190456,190457,190458] → f.indices k=a.indices k) ∧
      ∀ k,k∉[190401,190402,190410,190411,190419] → f.registers k=a.registers k:=by
  intro s ix polePtr terms ord node
  obtain ⟨route,hr,_⟩:=program_correct (useSavedLowFamily left) a pc
  let b:={run (useSavedLowFamily left) a with pc:=0}
  obtain ⟨g,load,hg,nodes,entry,gm,gi,gr⟩:=load_taylor_data target b rfl
  let e:={g with pc:=0}
  obtain ⟨v,f,orient,hf,vc,point,term,fm,fi,fr⟩:=orient_loaded_node left target e rfl
  have pn:pointAt e=node:=by change pointAt g=node;cases target <;> cases left <;> simpa [e,b,s,node,ix,polePtr,savedLowRank,useSavedLowFamily,run,applyAssignment,destination,value] using nodes
  have pe:termAt e=NLAPolynomialDegree.readComplex a.memory terms ord:=by
    change termAt g=NLAPolynomialDegree.readComplex a.memory terms ord
    cases target <;> cases left <;> simpa [e,b,s,terms,ord,savedLowRank,useSavedLowFamily,run,applyAssignment,destination,value] using entry
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ route hr (execute_sequence _ _ _ _ _ _ _ load hg orient),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,?_,term.trans pe,fm.trans gm,?_,?_⟩
  · change 6+1+(15+1+v)≤_;omega
  · rw [pn] at point;exact point
  · intro k good;simp at good
    refine (congrFun fi _).trans ((gi k (by simp;tauto)).trans ?_)
    cases left <;> simp [b,savedLowRank,useSavedLowFamily,run,applyAssignment,destination,value,Function.update_apply,good]
  · intro k good;simp at good
    exact (fr k (by tauto) (by tauto)).trans ((gr k (by simp;tauto)).trans (congrFun (run_reals (useSavedLowFamily left) a) k))
end NLARootBatch.MomentGeometry
end
