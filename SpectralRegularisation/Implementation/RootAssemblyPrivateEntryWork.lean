module


public import SpectralRegularisation.Implementation.RootAssemblyPrivateArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyPrivateTransferWork
public import SpectralRegularisation.Implementation.RootAssemblyChildReceiverWork
public import SpectralRegularisation.Implementation.RootOutputLiteralInputCopy

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPrivateEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootAssemblyPrivateArena NLARootAssemblyPrivateTransfer NLARealRegisterFrames

theorem otherBank (l k : Fin 4) (hk : l≠k) (i j : ℕ) : bank l i≠bank k j := by
  have neq : l.val≠k.val := fun h=>hk (Fin.ext h)
  have := l.isLt
  have := k.isLt
  unfold bank;omega

theorem indexFrame (l k : Fin 4) (hk : l≠k) (p : Program) (pc j : ℕ) :
    programKeepsIndex (instructions l pc p) (bank k j) := by
  induction p generalizing pc with
  | nil => rfl
  | cons i tail ih =>
    have h:=ih (pc+1)
    unfold programKeepsIndex at *
    simp only [instructions,List.all_cons,h,Bool.and_true]
    cases i <;> simp [first,middle,lastStep,Instruction.indexDestination,otherBank l k hk]

theorem realFrame (l k : Fin 4) (hk : l≠k) (p : Program) (pc j : ℕ) :
    programKeepsReal (instructions l pc p) (bank k j) := by
  induction p generalizing pc with
  | nil => rfl
  | cons i tail ih =>
    have h:=ih (pc+1)
    unfold programKeepsReal at *
    simp only [instructions,List.all_cons,h,Bool.and_true]
    cases i <;> simp [first,middle,lastStep,registerDestination,otherBank l k hk]

def args : List Assignment := [
  .literal 3 0,.add 32 0 3,.literal 2 4,.literal 7 1,.literal 8 4,
  .mul 6 0 0,.add 6 6 6,.literal 9 2,.add 6 6 9,.add 0 6 3,.add 5 6 3,.literal 4 0]

def entry : Program := sequenceProgram (program args) transfer

theorem initial_entry (n : ℕ) (A : CMatrix n) (delta : ℝ) :
    let s:=initialState n A delta
    let len:=NLALiteralInputCopy.length n
    ∃ u,execute entry (6*len+16) s=some u ∧ Halted entry u ∧
      Sim 0 len s.memory s {u with pc:=0} ∧
      (∀ k : Fin 4,k≠0 → ∀ i,u.indices (bank k i)=0 ∧ u.registers (bank k i)=0) := by
  intro s len
  let g:=run args s
  have start:=program_correct args s rfl
  have vals : g.indices 4=0 ∧ g.indices 5=len ∧ g.indices 6=len ∧
      g.indices 7=1 ∧ g.indices 8=4 ∧ g.indices 0=len ∧ g.indices 2=4 ∧ g.indices 32=n := by
    simp [g,args,run,applyAssignment,destination,value,s,len,initialState,NLALiteralInputCopy.length,two_mul]
  obtain ⟨src,dst,count,ss,ds,base,stride,dim⟩:=vals
  have gm : g.memory=s.memory := run_memory args s
  have gr : g.registers=s.registers := run_reals args s
  have gn (i : ℕ) (hi : 32 < i) : g.indices i=0 := by
    have e : g.indices i=s.indices i := by apply run_index_outside;simp [args,destination];omega
    rw [e];simp [s,initialState,show i≠0 by omega]
  obtain ⟨o,ex,halt,word,frame,idx,regs⟩:=copied len 0 len 1 4 g src dst count ss ds (by decide)
    (by intro j hj k hk;omega)
  have combined:=execute_sequence (program args) transfer s g o args.length (6*len+3) start.1 start.2.1 ex
  have get0:=execute_keeps_index transfer 0 _ {g with pc:=0} o (by unfold programKeepsIndex;decide) ex
  have get2:=execute_keeps_index transfer 2 _ {g with pc:=0} o (by unfold programKeepsIndex;decide) ex
  refine ⟨_,?_,halted_sequence _ _ _ halt,⟨rfl,get0.trans base,get2.trans stride,?_,?_,?_,?_⟩,?_⟩
  · rw [show 6*len+16=args.length+1+(6*len+3) by change 6*len+16=12+1+(6*len+3);omega];exact combined
  · intro i;exact (regs (bank 0 i) (by unfold bank;omega)).trans (congrFun gr _)
  · intro i
    change o.indices (bank 0 i)=s.indices i
    rw [idx _ (by unfold bank;omega)]
    cases i with
    | zero => exact dim
    | succ i => rw [gn _ (by unfold bank;simp <;> omega)];simp [s,initialState]
  · intro i
    change o.memory (len+4*i)=s.memory i
    by_cases hi : i<len
    · simpa [Nat.mul_comm,gm] using word i hi
    · have keep:=frame (len+4*i) (by intro j hj;omega)
      rw [keep,gm]
      exact (NLALiteralInputCopy.initial_beyond n A delta _ (by change len≤_;omega)).trans
        (NLALiteralInputCopy.initial_beyond n A delta _ (by change len≤_;omega)).symm
  · intro a ha
    exact (frame a (by intro j hj;simpa only [Nat.mul_comm j 4] using ha j)).trans (congrFun gm a)
  · intro k hk i
    have nk : k.val≠0 := fun e=>hk (Fin.ext e)
    have large : 32<bank k i := by unfold bank;omega
    exact ⟨(idx _ (by omega)).trans (gn _ large),(regs _ (by omega)).trans (congrFun gr _)⟩

end NLARootAssemblyPrivateEntry
end
