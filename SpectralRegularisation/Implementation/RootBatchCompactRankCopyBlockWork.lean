module

public import SpectralRegularisation.Implementation.RootBatchProtectedMomentsForRankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.RankStorage
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARealRegisterFrames
def copyArgs (src dst len : ℕ) : List Assignment:=[.literal 3 0,.add 0 len 3,.add 15 src 3,.add 16 dst 3]
def copyBlock (src dst len : ℕ):=sequenceProgram (program (copyArgs src dst len)) copyWordsProgram
theorem copy_block {src dst len : ℕ}(hs : 20 ≤ src)(hd : 20 ≤ dst)(hl : 20 ≤ len)(a : MachineState)(pc : a.pc=0) : let c:=a.indices len
    let x:=a.indices src
    let y:=a.indices dst
    y+c ≤ x ∨ x+c ≤ y → ∃t f,execute (copyBlock src dst len) t a=some f ∧ Halted (copyBlock src dst len) f ∧
      t ≤ 6*c+11 ∧ (∀j,j  <  c → f.memory (y+j)=a.memory (x+j)) ∧ (∀u,u  <  y ∨ y+c ≤ u → f.memory u=a.memory u) ∧
      (∀ i : ℕ, 20  ≤  i → f.indices i=a.indices i) ∧ ∀ i : ℕ, 9  ≤  i → f.registers i=a.registers i:=by
  intro c x y disjoint
  let b:=run (copyArgs src dst len) a
  obtain ⟨go,hb,_⟩:=program_correct (copyArgs src dst len) a pc
  let v : MachineState:={b with pc:=0}
  have ptr(i : ℕ)(hi : 20 ≤ i) : v.indices i=a.indices i:=by
    simp [v,b,copyArgs,run,applyAssignment,destination,value,Function.update_of_ne (show i ≠ 3 by omega),
      Function.update_of_ne (show i ≠ 0 by omega),Function.update_of_ne (show i ≠ 15 by omega),Function.update_of_ne (show i ≠ 16 by omega)]
  have out : v.indices 0=c ∧ v.indices 15=x ∧ v.indices 16=y:=by
    simp [v,b,c,x,y,copyArgs,run,applyAssignment,destination,value,Function.update_of_ne (show len ≠ 3 by omega),
      Function.update_of_ne (show src ≠ 0 by omega),Function.update_of_ne (show src ≠ 3 by omega),
      Function.update_of_ne (show dst ≠ 0 by omega),Function.update_of_ne (show dst ≠ 3 by omega),Function.update_of_ne (show dst ≠ 15 by omega)]
  have mem : v.memory=a.memory:=run_memory _ _
  obtain ⟨t,f,step,hf,words,frame,_,indx,price⟩:=copyWordsProgram_correct c x y v rfl out.1 out.2.1 out.2.2 disjoint
  have field : ∀ i : ℕ, 9  ≤  i → f.registers i=v.registers i:=by
    exact execute_keeps_large_reals copyWordsProgram 9 t v f (by unfold programRealWritesBelow;decide +kernel) step
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hb step,halted_sequence _ _ _ hf,by change 4+1+t ≤ _;omega,
    fun j hj=>(words j hj).trans (congrFun mem _),fun u hu=>(frame u hu).trans (congrFun mem u),
    fun i hi=>(indx i (by omega)).trans (ptr i hi),fun i hi=>(field i hi).trans (congrFun (run_reals (copyArgs src dst len) a) i)⟩
end NLARootBatch.RankStorage
end
