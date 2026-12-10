module


public import SpectralRegularisation.Implementation.RootAssemblyPrivateReturnArgsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPrivateReturn
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootAssemblyPrivateArena
  NLARootAssemblyPrivateTransfer NLARootAssemblyPrivateEntry NLARootAssemblyPrivateDescent

structure Returned (l k : Fin 4) (a d frontier : ℕ) (s f : MachineState) : Prop where
  offset : f.indices 0=a+l.val
  stride : f.indices 2=4
  outputPointer : f.indices (bank l 150100)=frontier
  frontierWord : f.indices (bank l 31)=frontier+words d
  output : ∀ i,i<words d →
    f.memory (a+l.val+4*(frontier+i))=s.memory (a+k.val+4*i)
  frame : ∀ t,(∀ i,i<words d → a+l.val+4*(frontier+i)≠t) → f.memory t=s.memory t
  indices : ∀ i,32 ≤ i → i≠bank l 31 → i≠bank l 150100 → f.indices i=s.indices i
  reals : ∀ i,32 ≤ i → f.registers i=s.registers i

theorem return_copy (l k : Fin 4) (ne : l≠k) (s : MachineState) (a d frontier : ℕ)
    (offset : s.indices 0=a+k.val) (stride : s.indices 2=4)
    (fr : s.indices (bank l 31)=frontier) (dim : s.indices (bank l 150083)=d) :
    ∃ f,execute (returnProgram l k) (6*words d+21) {s with pc:=0}=some f ∧ Halted (returnProgram l k) f ∧
      Returned l k a d frontier s f := by
  let src:=a+k.val
  let dst:=a+l.val+4*frontier
  let g:=run (args l k) {s with pc:=0}
  have ea:=program_correct (args l k) {s with pc:=0} rfl
  obtain ⟨isrc,idst,ic,ss,ds,off,st,old,top,high⟩:=return_args l k s a d frontier offset stride fr dim
  have sep (j : ℕ) (_ : j<words d) (i : ℕ) (_ : i<words d) : src+j*4≠dst+i*4 := by
    have eq : dst+i*4=a+l.val+4*(frontier+i):=by dsimp [dst];ring
    rw [eq];simpa only [src,Nat.mul_comm j 4] using different_class k l ne.symm a j (frontier+i)
  obtain ⟨o,ex,halt,word,frame,idx,reg⟩:=copied (words d) src dst 4 4 g isrc idst ic ss ds (by decide) sep
  have combined:=execute_sequence (program (args l k)) transfer {s with pc:=0} g o _ _ ea.1 ea.2.1 ex
  have get0:=execute_keeps_index transfer 0 _ {g with pc:=0} o (by unfold programKeepsIndex;decide) ex
  have get2:=execute_keeps_index transfer 2 _ {g with pc:=0} o (by unfold programKeepsIndex;decide) ex
  have gm : g.memory=s.memory:=run_memory _ _
  have gr : g.registers=s.registers:=run_reals _ _
  have bigh (x : Fin 4) (i : ℕ) : 32 ≤ bank x i:=by unfold bank;omega
  have ri (i : ℕ) (big : 32 ≤ i) : o.indices i=g.indices i:=idx i (by omega)
  refine ⟨_,?_,halted_sequence _ _ _ halt,⟨get0.trans off,get2.trans st,(ri _ (bigh _ _)).trans old,
    (ri _ (bigh _ _)).trans top,?_,?_,?_,?_⟩⟩
  · rw [show 6*words d+21=(args l k).length+1+(6*words d+3) by change 6*words d+21=17+1+(6*words d+3);omega]
    exact combined
  · intro i hi
    have eq : dst+i*4=a+l.val+4*(frontier+i):=by dsimp [dst];ring
    have value:=word i hi
    rw [eq,gm] at value
    simpa only [src,Nat.mul_comm i 4,relocateState] using value
  · intro b hb
    refine (frame b (fun j hj=>?_)).trans (congrFun gm b)
    have eq : dst+j*4=a+l.val+4*(frontier+j):=by dsimp [dst];ring
    rw [eq];exact hb j hj
  · intro i hi n1 n2;exact (ri _ hi).trans (high i hi n2 n1)
  · intro i hi;exact (reg _ (by omega)).trans (congrFun gr i)

end NLARootAssemblyPrivateReturn
end
