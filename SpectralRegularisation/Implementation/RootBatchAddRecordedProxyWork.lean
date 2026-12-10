module

public import SpectralRegularisation.Implementation.RootBatchNominalLedgerAllRowsWork
public import SpectralRegularisation.Implementation.RealWordAddWork
public import SpectralRegularisation.Implementation.UniformThinProductRootWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.Log.Nominal
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAMatrixMemoryRefinement NLARealWordAdd
def addProxyArgs:List Assignment:=[.literal 187733 0,.literal 187735 2,.mul 0 130800 130800,.mul 0 187735 0,
  .add 15 118000 187733,.add 16 187734 187733,.add 17 31 187733,.add 187736 31 187733,.add 31 17 0]
def addOldProxy:=sequenceProgram (program addProxyArgs) addProgram
theorem add_original_proxy (n:ℕ)(a:MachineState)(pc:a.pc=0)(order:a.indices 130800=n)
    (old:a.indices 118000+2*(n*n)≤a.indices 31)(inc:a.indices 187734+2*(n*n)≤a.indices 31):
    ∃ t f,execute addOldProxy t a=some f ∧ Halted addOldProxy f ∧ t≤18*(n*n)+17 ∧
      f.indices 187736=a.indices 31 ∧ f.indices 31=a.indices 31+2*(n*n) ∧
      readMatrix f.memory (f.indices 187736) n=readMatrix a.memory (a.indices 118000) n+readMatrix a.memory (a.indices 187734) n ∧
      (∀ x,x < a.indices 31 ∨ a.indices 31+2*(n*n)≤x → f.memory x=a.memory x) ∧
      (∀ x,32≤x → x∉[187733,187735,187736] → f.indices x=a.indices x) ∧ ∀ x,3≤x → f.registers x=a.registers x:=by
  let c:MachineState:={run addProxyArgs a with pc:=0}
  have asg:c.indices 0=2*(n*n) ∧ c.indices 15=a.indices 118000 ∧ c.indices 16=a.indices 187734 ∧ c.indices 17=a.indices 31 ∧
      c.indices 187736=a.indices 31 ∧ c.indices 31=a.indices 31+2*(n*n):=by simp [c,addProxyArgs,run,applyAssignment,value,destination,order]
  obtain ⟨sz,l,r,out,ptr,top⟩:=asg
  have cm:c.memory=a.memory:=run_memory _ _
  obtain ⟨t,f,ex,hf,_,time,data,frame,_,ix,re⟩:=addProgram_correct _ _ _ _ c rfl sz l r out (Or.inr old) (Or.inr inc)
  have init:=program_correct addProxyArgs a pc
  have dest:f.indices 187736=a.indices 31:=(ix _ (by decide)).trans ptr
  refine ⟨_,_,execute_sequence _ _ _ _ _ 9 _ init.1 init.2.1 ex,halted_sequence _ _ _ hf,by omega,dest,(ix _ (by decide)).trans top,?_,?_,?_,?_⟩
  · change readMatrix f.memory (f.indices 187736) n=_;rw [dest]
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
    change (run addProxyArgs a).indices x=a.indices x
    apply run_index_outside;simp [addProxyArgs,destination];simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe;omega
  · intro x ht;exact (re x ht).trans (congrFun (run_reals addProxyArgs a) x)
end NLARootBatch.Log.Nominal
end
