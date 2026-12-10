module

public import SpectralRegularisation.Implementation.RootAssemblyExecutedGrowingSourceWork
public import SpectralRegularisation.Implementation.RealWordAddWork
public import SpectralRegularisation.Implementation.UniformThinProductRootWork

@[expose] public section
/-! The paid real-word addition follows `NLARootBatch.Log.Nominal.add_original_proxy`, with the source and destination registers of the actual-matrix reconstruction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.ActualTrial
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAMatrixMemoryRefinement NLARealWordAdd
def addTrialArgs:List Assignment:=[.literal 193033 0,.literal 193034 2,.mul 0 180000 180000,.mul 0 193034 0,
  .add 15 120001 193033,.add 16 193005 193033,.add 17 31 193033,.add 193006 31 193033,.add 31 17 0]
def addOldTrial:=sequenceProgram (program addTrialArgs) addProgram
theorem add_original_trial (n:ℕ)(a:MachineState)(pc:a.pc=0)(order:a.indices 180000=n)
    (old:a.indices 120001+2*(n*n)≤a.indices 31)(inc:a.indices 193005+2*(n*n)≤a.indices 31):
    ∃ t f,execute addOldTrial t a=some f ∧ Halted addOldTrial f ∧ t≤18*(n*n)+17 ∧
      f.indices 193006=a.indices 31 ∧ f.indices 31=a.indices 31+2*(n*n) ∧
      readMatrix f.memory (f.indices 193006) n=readMatrix a.memory (a.indices 120001) n+readMatrix a.memory (a.indices 193005) n ∧
      (∀ x,x < a.indices 31 ∨ a.indices 31+2*(n*n)≤x → f.memory x=a.memory x) ∧
      (∀ x,32≤x → x∉[193033,193034,193006] → f.indices x=a.indices x) ∧ ∀ x,3≤x → f.registers x=a.registers x:=by
  let c:MachineState:={run addTrialArgs a with pc:=0}
  have asg:c.indices 0=2*(n*n) ∧ c.indices 15=a.indices 120001 ∧ c.indices 16=a.indices 193005 ∧ c.indices 17=a.indices 31 ∧
      c.indices 193006=a.indices 31 ∧ c.indices 31=a.indices 31+2*(n*n):=by simp [c,addTrialArgs,run,applyAssignment,value,destination,order]
  obtain ⟨sz,l,r,out,ptr,top⟩:=asg
  have cm:c.memory=a.memory:=run_memory _ _
  obtain ⟨t,f,ex,hf,_,time,data,frame,_,ix,re⟩:=addProgram_correct _ _ _ _ c rfl sz l r out (Or.inr old) (Or.inr inc)
  have init:=program_correct addTrialArgs a pc
  have dest:f.indices 193006=a.indices 31:=(ix _ (by decide)).trans ptr
  refine ⟨_,_,execute_sequence _ _ _ _ _ 9 _ init.1 init.2.1 ex,halted_sequence _ _ _ hf,by omega,dest,(ix _ (by decide)).trans top,?_,?_,?_,?_⟩
  · change readMatrix f.memory (f.indices 193006) n=_;rw [dest]
    ext i j
    have pos:=rowMajor_lt n i.val j.val i.isLt j.isLt
    have wr:=data (2*(n*i.val+j.val)) (by omega)
    have wi:=data (2*(n*i.val+j.val)+1) (by omega)
    rw [cm] at wr wi
    apply Complex.ext
    · simpa [readMatrix,NLAMatrixBlockGather.complexWord] using wr
    · simpa [readMatrix,NLAMatrixBlockGather.complexWord,Nat.add_assoc] using wi
  · intro x h;exact (frame x h).trans (congrFun cm x)
  · intro x ht safe
    apply (ix x (by omega)).trans
    change (run addTrialArgs a).indices x=a.indices x
    apply run_index_outside;simp [addTrialArgs,destination];simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe;omega
  · intro x ht;exact (re x ht).trans (congrFun (run_reals addTrialArgs a) x)
end NLARootBatch.ActualTrial
end
