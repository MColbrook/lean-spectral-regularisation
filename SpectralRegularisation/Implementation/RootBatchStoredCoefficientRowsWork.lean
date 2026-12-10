module

public import SpectralRegularisation.Implementation.RootBatchGatherExecutionWork

@[expose] public section

/-! Gather rows from any pair of resident coefficient arrays using the same
strict-score test at each original label. Both the row width and the
source addresses come from genuine RAM ports. Precomputed cofactor rows
can therefore be reused without recomputing a dense adjoint. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def coefficientArgs : List Assignment := [
  .literal 130864 0,.literal 130862 1,.literal 130863 2,.add 130874 131603 130864,
  .add 130850 131602 130864,.add 130851 107700 130864,.add 130852 131604 130864,
  .add 130853 131605 130864,.add 130854 114011 130864,.add 130857 31 130864,
  .mul 130875 130874 130851,.add 130858 130857 130875,.add 31 130858 130875,
  .literal 130860 0,.literal 130861 0]

def coefficientInit (a : MachineState) := run coefficientArgs a

structure CoefficientSetup (a b : MachineState) : Prop where
  nword : b.indices 130850=a.indices 131602
  mword : b.indices 130851=a.indices 107700
  query : b.indices 130852=a.indices 131604
  companion : b.indices 130853=a.indices 131605
  scores : b.indices 130854=a.indices 114011
  first : b.indices 130857=a.indices 31
  second : b.indices 130858=a.indices 31+a.indices 131603*a.indices 107700
  frontier : b.indices 31=a.indices 31+a.indices 131603*a.indices 107700+a.indices 131603*a.indices 107700
  selected : b.indices 130860=0
  cursor : b.indices 130861=0
  one : b.indices 130862=1
  two : b.indices 130863=2
  width : b.indices 130874=a.indices 131603
  memory : b.memory=a.memory
  registers : b.registers=a.registers

theorem coefficient_allocation (a : MachineState) (pc : a.pc=0) :
    execute (program coefficientArgs) 15 a=some (coefficientInit a) ∧ Halted (program coefficientArgs) (coefficientInit a) ∧
    CoefficientSetup a (coefficientInit a) := by
  obtain ⟨ex,ht,_⟩:=program_correct coefficientArgs a pc
  refine ⟨ex,ht,?_⟩
  constructor
  all_goals try (first | exact run_memory _ _ | exact run_reals _ _)
  all_goals simp [coefficientInit,coefficientArgs,run,applyAssignment,value,destination]

def coefficientLabels (a : MachineState) := labels (appliedFlag a) (a.indices 107700) (a.indices 131602)

def coefficientRowProgram := sequenceProgram (program coefficientArgs) gatherLoop

theorem coefficient_rows (a : MachineState) (pc : a.pc=0)
    (queries : a.indices 131604+a.indices 131603*a.indices 131602≤a.indices 31)
    (companions : a.indices 131605+a.indices 131603*a.indices 131602≤a.indices 31)
    (scores : a.indices 114011+2*a.indices 131602≤a.indices 31) :
    ∃ t f,execute coefficientRowProgram t a=some f ∧ Halted coefficientRowProgram f ∧
      t≤8*a.indices 131602+(12*a.indices 131603+33)*(coefficientLabels a).length+17 ∧
      f.indices 130857=a.indices 31 ∧ f.indices 130858=a.indices 31+a.indices 131603*a.indices 107700 ∧
      f.indices 31=a.indices 31+a.indices 131603*a.indices 107700+a.indices 131603*a.indices 107700 ∧ f.indices 130860=(coefficientLabels a).length ∧
      Panel f.memory a.memory (f.indices 130857) (a.indices 131604) (a.indices 131603) (coefficientLabels a) ∧
      Panel f.memory a.memory (f.indices 130858) (a.indices 131605) (a.indices 131603) (coefficientLabels a) ∧
      (∀ x,x<a.indices 31→f.memory x=a.memory x) := by
  obtain ⟨head,hh,setup⟩:=coefficient_allocation a pc
  let b:={coefficientInit a with pc:=0}
  have boot : CoefficientSetup a b:={setup with}
  have ar : Arena b:=by
    refine ⟨?_,?_,?_,?_,boot.one,boot.two⟩
    · rwa [boot.query,boot.width,boot.nword,boot.first]
    · rwa [boot.companion,boot.width,boot.nword,boot.first]
    · rwa [boot.scores,boot.nword,boot.first]
    · rw [boot.first,boot.width,boot.mword,boot.second]
  obtain ⟨u,c,ec,hc,data,cap⟩:=gather_loop b rfl boot.selected boot.cursor ar
  have flagEq : flagWord b=appliedFlag a:=by
    funext j;unfold flagWord appliedFlag;rw [boot.registers,boot.memory,boot.scores]
  have id : chosenIds b (a.indices 131602)=coefficientLabels a:=by unfold chosenIds coefficientLabels;rw [flagEq,boot.mword]
  rw [boot.nword] at cap data
  rw [boot.width,id] at cap
  have eL:=(data.metadata 130857 (by unfold stable;decide) (by decide)).trans boot.first
  have eR:=(data.metadata 130858 (by unfold stable;decide) (by decide)).trans boot.second
  have last : c.indices 31=a.indices 31+a.indices 131603*a.indices 107700+a.indices 131603*a.indices 107700:=by
    have e:=(execute_keeps_index gatherLoop 31 u b c (by unfold programKeepsIndex;decide) ec).trans boot.frontier
    omega
  let f:=relocateState (program coefficientArgs).length c
  have frame (x : ℕ) (hx : x<a.indices 31) : f.memory x=a.memory x:=by
    have l : x<b.indices 130857:=by rw [boot.first];exact hx
    have r : x<b.indices 130858:=by rw [boot.second];omega
    exact (data.memory x (Or.inl l) (Or.inl r)).trans (congrFun boot.memory x)
  refine ⟨_,f,execute_sequence _ _ _ _ _ _ _ head hh ec,halted_sequence _ _ _ hc,by omega,eL,eR,last,
    data.counter.trans (congrArg List.length id),?_,?_,frame⟩
  · have h:=data.left;rw [boot.memory,boot.first,boot.query,boot.width,id] at h
    change Panel c.memory _ (c.indices 130857) _ _ _;rwa [eL]
  · have h:=data.right;rw [boot.memory,boot.second,boot.companion,boot.width,id] at h
    change Panel c.memory _ (c.indices 130858) _ _ _;rwa [eR]

end NLARootBatch.Gather
end
