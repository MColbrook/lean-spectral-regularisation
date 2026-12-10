module

public import SpectralRegularisation.Implementation.RootRecurrentSelectorFrameWork
public import SpectralRegularisation.Implementation.RootInstalledArrayViewsWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsPublicWork

@[expose] public section

/-! Run the existing sign-and-adjustment routine with the weights from a later
physical reference selector. Zero weights and the selected index masks are
read as produced by that selector. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecurrentDirection
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLANaturalIndexCode
  NLARootReferenceContinuation NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement
  NLAIndividualAllocatedDirectionsProgram NLAIndividualAllocatedDirectionsState NLAIndividualAllocatedDirections NLAIndividualAllocatedDirectionsExecution

def args : List Assignment := [.literal 121090 0,.add 110001 120002 121090,
  .add 110002 120003 121090,.add 110003 114012 121090]
def input (s : MachineState) := {run args {s with pc:=0} with pc:=0}
def code := sequenceProgram (program args) individualProgram

theorem ports (s : MachineState) :
    (input s).indices 110001=s.indices 120002 ∧ (input s).indices 110002=s.indices 120003 ∧
    (input s).indices 110003=s.indices 114012 ∧ (input s).indices 0=s.indices 0 ∧
    (input s).indices 31=s.indices 31 ∧ (input s).memory=s.memory := by
  simp [input,args,run,applyAssignment,destination,value]

theorem from_raw_weights {n : ℕ} (a s : MachineState) (nd : s.indices 0=n) (hn : 2≤n)
    (raw : NLAIndividualReferenceSelectorWeightRoot.Result a s)
    (live : StoredSpans n s.indices) (xw : physicalX n s*physicalW n s=1) (wx : physicalW n s*physicalX n s=1) :
    ∃ (t k : ℕ) (f : MachineState),execute code t {s with pc:=0}=some f ∧ Halted code f ∧
      t≤5+20000*(n+1)^2 ∧ Result (input s) f k ∧
      ∀ i : Fin ((input s).indices 0),inputWeights (input s) i=(NLAIndividualReferenceSelector.weight a i.val:ℝ) := by
  let b:=input s
  obtain ⟨px,pw,weights,dim,fr,mem⟩:=ports s
  have bn : b.indices 0=n:=dim.trans nd
  have na:=raw.cache.stable.dimension.symm.trans nd
  have xs : b.indices 110001+2*(b.indices 0*b.indices 0)≤b.indices 31:=by
    rw [px,bn,fr];simpa only [Nat.mul_assoc] using live.right
  have ws : b.indices 110002+2*(b.indices 0*b.indices 0)≤b.indices 31:=by
    rw [pw,bn,fr];simpa only [Nat.mul_assoc] using live.inverse
  have gs : b.indices 110003+b.indices 0≤b.indices 31:=by
    rw [weights,bn,fr,raw.cache.stable.weight_pointer,raw.cache.stable.frontier,na];omega
  have both (m : ℕ) (eq : m=n) : readMatrix s.memory (s.indices 120002) m*readMatrix s.memory (s.indices 120003) m=1 ∧
      readMatrix s.memory (s.indices 120003) m*readMatrix s.memory (s.indices 120002) m=1:=by
    subst m;simp only [NLARootInstalledArrayViews.matrix_words];exact ⟨xw,wx⟩
  have rev : inputX b*inputY b=1 ∧ inputY b*inputX b=1:=by
    unfold inputX inputY
    rw [mem,px,pw];exact both _ bn
  have values (i : Fin (b.indices 0)) : inputWeights b i=(NLAIndividualReferenceSelector.weight a i.val:ℝ):=by
    change b.memory (b.indices 110003+i.val)=_
    rw [mem,weights,raw.cache.stable.weight_pointer]
    exact raw.cache.words i.val (by rw [na,←bn];exact i.isLt)
  obtain ⟨t,f,k,ex,halt,cost,res⟩:=NLAIndividualAllocatedDirections.program_correct b rfl (by rw [bn];omega) xs ws gs
    rev.1 rev.2 (by intro i;rw [values];positivity)
  have init:=program_correct args {s with pc:=0} rfl
  have trace:=execute_sequence _ _ _ _ _ _ _ init.1 init.2.1 ex
  have stop:=halted_sequence (program args) _ f halt
  rw [bn] at cost
  exact ⟨_,k,_,trace,stop,by change 4+1+t≤_;omega,res.pc_transfer _,values⟩

end NLARootRecurrentDirection
end
