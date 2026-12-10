module

public import SpectralRegularisation.Implementation.RootBatchGatherLoopWork

@[expose] public section

/-! Full charged construction of the two row-major sign panels. The
selector reads the actual fresh squared-score table in ascending label
order. Only the first m passing rows incur the copy charge. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def gatherCode := sequenceProgram (program allocate) gatherLoop
def appliedFlag (a : MachineState) (i : ℕ) := decide (a.registers 114001^2<a.memory (a.indices 114011+2*i))
def selectedRows (a : MachineState) := labels (appliedFlag a) (a.indices 107700) (a.indices 0)

theorem gather_rows (a : MachineState) (pc : a.pc=0)
    (ls : a.indices 113611+2*a.indices 0*a.indices 0≤a.indices 31)
    (rs : a.indices 113612+2*a.indices 0*a.indices 0≤a.indices 31)
    (scores : a.indices 114011+2*a.indices 0≤a.indices 31) :
    ∃ t f,execute gatherCode t a=some f ∧ Halted gatherCode f ∧
      t≤8*a.indices 0+(24*a.indices 0+33)*(selectedRows a).length+24 ∧
      Progress {init a with pc:=0} (a.indices 0) f ∧
      chosenIds {init a with pc:=0} (a.indices 0)=selectedRows a ∧
      f.indices 130860=(selectedRows a).length ∧
      Panel f.memory a.memory (a.indices 31+leftBase (a.indices 0) (a.indices 107700)) (a.indices 113611) (2*a.indices 0) (selectedRows a) ∧
      Panel f.memory a.memory (a.indices 31+rightBase (a.indices 0) (a.indices 107700)) (a.indices 113612) (2*a.indices 0) (selectedRows a) ∧
      (∀ x,x<a.indices 31→f.memory x=a.memory x) := by
  obtain ⟨eb,hb,head⟩:=allocation a pc
  let b:={init a with pc:=0}
  have boot : Setup a b:={head with}
  have arena : Arena b:=by
    refine ⟨?_,?_,?_,?_,boot.one,boot.two⟩
    · rw [boot.lSource,boot.stride,boot.nword,boot.lOut];omega
    · rw [boot.rSource,boot.stride,boot.nword,boot.lOut];omega
    · rw [boot.scores,boot.nword,boot.lOut];omega
    · rw [boot.lOut,boot.stride,boot.mword,boot.rOut,rightBase];omega
  obtain ⟨u,c,ec,hc,data,cap⟩:=gather_loop b rfl boot.selected boot.counter arena
  have flagEq : flagWord b=appliedFlag a:=by
    funext i;unfold flagWord appliedFlag;rw [boot.registers,boot.memory,boot.scores]
  have labelEq : chosenIds b (a.indices 0)=selectedRows a:=by
    unfold chosenIds selectedRows;rw [flagEq,boot.mword]
  rw [boot.nword] at data cap
  rw [boot.stride,labelEq] at cap
  have run:=execute_sequence (program allocate) gatherLoop a (init a) c 22 u eb hb ec
  let f:=relocateState (program allocate).length c
  have low (x : ℕ) (hx : x<a.indices 31) : f.memory x=a.memory x:=by
    have lf : x<b.indices 130857:=by rw [boot.lOut];omega
    have rf : x<b.indices 130858:=by rw [boot.rOut];omega
    exact (data.memory x (Or.inl lf) (Or.inl rf)).trans (congrFun boot.memory x)
  refine ⟨_,f,run,halted_sequence _ _ _ hc,?_,{data with},labelEq,data.counter.trans (congrArg List.length labelEq),?_,?_,low⟩
  · rw [show (24*a.indices 0+33)=12*(2*a.indices 0)+33 by omega]
    omega
  · have hw:=data.left;rw [boot.memory,boot.lOut,boot.lSource,boot.stride,labelEq] at hw;exact hw
  · have hw:=data.right;rw [boot.memory,boot.rOut,boot.rSource,boot.stride,labelEq] at hw;exact hw

end NLARootBatch.Gather
end
