module

public import SpectralRegularisation.Implementation.RootBatchGatherPairWork
public import SpectralRegularisation.Implementation.RootBatchGatherGuardWork
public import SpectralRegularisation.Implementation.IndividualPhysicalSignsFramesWork

@[expose] public section

/-! A whole marked-label step copies both rows and advances the selected
count, or leaves memory alone. Its variable cost charges the row copy
only when a new label is actually selected. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def bump : Program := [.indexAdd 130860 130860 130862 1,.halt]
def bumped (a : MachineState) : MachineState:=
  {a with pc:=1,indices:=Function.update a.indices 130860 (a.indices 130860+a.indices 130862)}
def takeBody := sequenceProgram pairCode bump
def stepCode := guardCode takeBody

theorem bump_correct (a : MachineState) (pc : a.pc=0) : execute bump 1 a=some (bumped a) ∧ Halted bump (bumped a) := by
  constructor
  · simp [bump,bumped,pc,execute,step]
  · rfl

def stable (i : ℕ) : Prop := 130800 ≤ i ∧ i≠130860 ∧ (i<130880 ∨ 130892 ≤ i)
def chosen (a : MachineState) : Prop := room a ∧ marked a

structure StepMemory (a b : MachineState) : Prop where
  left : ∀ j,j<a.indices 130874→b.memory (destL a+j)=a.memory (srcL a+j)
  right : ∀ j,j<a.indices 130874→b.memory (destR a+j)=a.memory (srcR a+j)
  memory : ∀ x,Copy.outside x (destL a) (a.indices 130874)→Copy.outside x (destR a) (a.indices 130874)→b.memory x=a.memory x

theorem step_scalar_frame {t : ℕ} {a b : MachineState} (ex : execute stepCode t a=some b) :
    ∀ i,10 ≤ i→b.registers i=a.registers i := by
  have bounded : NLARealRegisterFrames.programRealWritesBelow stepCode 10:=by
    unfold NLARealRegisterFrames.programRealWritesBelow
    decide +kernel
  exact NLARealRegisterFrames.execute_keeps_large_reals stepCode 10 t a b bounded ex

theorem step_yes (a : MachineState) (yes : chosen a) (one : a.indices 130862=1)
    (lsep : srcL a+a.indices 130874≤destL a)
    (rsep : srcR a+a.indices 130874≤destL a)
    (sep : destL a+a.indices 130874≤destR a) :
    ∃ t f,execute stepCode t {a with pc:=0}=some f ∧ Halted stepCode f ∧ t≤12*a.indices 130874+39 ∧
      f.indices 130860=a.indices 130860+1 ∧ StepMemory a f ∧ ∀ i,stable i→f.indices i=a.indices i := by
  let start:=checkedState a 0
  have se (i : ℕ) (hi : i≠130890) (hj : i≠130891) : start.indices i=a.indices i:=checked_index _ _ _ hi hj
  have lc : srcL start=srcL a:=by simp [srcL,start,checkedState]
  have rc : srcR start=srcR a:=by simp [srcR,start,checkedState]
  have ld : destL start=destL a:=by simp [destL,start,checkedState]
  have rd : destR start=destR a:=by simp [destR,start,checkedState]
  have str : start.indices 130874=a.indices 130874:=se _ (by decide) (by decide)
  obtain ⟨t,b,eb,hb,tb,pair⟩:=pair_correct start rfl (by rwa [lc,str,ld]) (by rwa [rc,str,ld]) (by rwa [ld,str,rd])
  obtain ⟨ec,hc⟩:=bump_correct {b with pc:=0} rfl
  let c:=bumped {b with pc:=0}
  have sub:=execute_sequence pairCode bump start b c t 1 eb hb ec
  have hh:=halted_sequence pairCode bump c hc
  obtain ⟨ex,ht⟩:=guard_yes yes.1 yes.2 sub hh
  let f:=relocateState 6 (relocateState pairCode.length c)
  have ii (i : ℕ) (h : i<130880 ∨ 130892 ≤ i) (hhi : 130800 ≤ i) : b.indices i=a.indices i :=
    (pair.indices i hhi (by omega)).trans (se _ (by omega) (by omega))
  have cnt : f.indices 130860=a.indices 130860+1:=by
    change Function.update b.indices 130860 (b.indices 130860+b.indices 130862) 130860=_
    rw [Function.update_self,ii 130860 (by decide) (by decide),ii 130862 (by decide) (by decide),one]
  refine ⟨_,f,ex,ht,?_,cnt,⟨?_,?_,?_⟩,?_⟩
  · rw [str] at tb;omega
  · intro j hj;exact ld ▸ lc ▸ pair.left _ (str ▸ hj)
  · intro j hj;exact rd ▸ rc ▸ pair.right _ (str ▸ hj)
  · intro x h1 h2;exact pair.memory x (by rwa [ld,str]) (by rwa [rd,str])
  · intro i hi
    change Function.update b.indices 130860 _ i=_
    rw [Function.update_of_ne hi.2.1,ii i hi.2.2 hi.1]

theorem step_no (a : MachineState) (no : ¬chosen a) :
    ∃ t f,execute stepCode t {a with pc:=0}=some f ∧ Halted stepCode f ∧ t≤6 ∧
      f.indices 130860=a.indices 130860 ∧ f.memory=a.memory ∧ ∀ i,stable i→f.indices i=a.indices i := by
  by_cases space : room a
  · have noMark : ¬marked a:=fun m=>no ⟨space,m⟩
    obtain ⟨e,h⟩:=guard_no takeBody a space noMark
    refine ⟨6,_,e,h,le_rfl,checked_index _ _ _ (by decide) (by decide),rfl,?_⟩
    intro i hi
    exact checked_index _ _ _ (by unfold stable at hi;omega) (by unfold stable at hi;omega)
  · obtain ⟨e,h⟩:=guard_full takeBody a space
    exact ⟨1,_,e,h,by decide,rfl,rfl,fun _ _=>rfl⟩

end NLARootBatch.Gather
end
