module


public import SpectralRegularisation.Implementation.RootAssemblyPrivateDescentArgsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPrivateDescent
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
 NLARootAssemblyPrivateArena NLARootAssemblyPrivateTransfer NLARootAssemblyPrivateEntry
 NLARealRegisterFrames

structure Clean (l : Fin 4) (a : ℕ) (s : MachineState) : Prop where
  memory : ∀ i,s.memory (a+l.val+4*i)=0
  indices : ∀ i,s.indices (bank l i)=0
  reals : ∀ i,s.registers (bank l i)=0

structure Holds (l : Fin 4) (a : ℕ) (s f : MachineState) : Prop where
  memory : ∀ i,f.memory (a+l.val+4*i)=s.memory (a+l.val+4*i)
  indices : ∀ i,f.indices (bank l i)=s.indices (bank l i)
  reals : ∀ i,f.registers (bank l i)=s.registers (bank l i)

theorem Clean.of_holds {l : Fin 4} {a : ℕ} {s f : MachineState} (C : Clean l a s) (h : Holds l a s f) :
    Clean l a f := ⟨fun i=>(h.memory i).trans (C.memory i),fun i=>(h.indices i).trans (C.indices i),
      fun i=>(h.reals i).trans (C.reals i)⟩

theorem start_child (l k : Fin 4) (ne : l≠k) (a d ptr : ℕ) (X : CMatrix d) (δ : ℝ)
    (s : MachineState) (offset : s.indices 0=a+l.val) (stride : s.indices 2=4)
    (packet : s.indices (bank l 150087)=ptr) (dim : s.indices (bank l 150083)=d)
    (literal : ∀ i,i<NLALiteralInputCopy.length d →
      s.memory (a+l.val+4*(ptr+i))=(initialState d X δ).memory i) (clean : Clean k a s) :
    ∃ f,execute (descend l k) (6*NLALiteralInputCopy.length d+19) {s with pc:=0}=some f ∧ Halted (descend l k) f ∧
      Sim k (a+k.val) s.memory (initialState d X δ) {f with pc:=0} ∧
      ∀ j : Fin 4,j≠k → Holds j a s f := by
  let src:=a+l.val+4*ptr
  let dst:=a+k.val
  let len:=NLALiteralInputCopy.length d
  let g:=run (args l k) {s with pc:=0}
  have ea:=program_correct (args l k) {s with pc:=0} rfl
  obtain ⟨isrc,idst,ic,ss,ds,off,st,ord,high⟩:=args_correct l k s a d ptr offset stride packet dim
  have sep (j : ℕ) (_ : j<len) (i : ℕ) (_ : i<len) : src+j*4≠dst+i*4 := by
    have eq : src+j*4=a+l.val+4*(ptr+j):=by dsimp [src];ring
    rw [eq];simpa only [dst,Nat.mul_comm i 4] using different_class l k ne a (ptr+j) i
  obtain ⟨o,ex,halt,word,frame,idx,reg⟩:=copied len src dst 4 4 g isrc idst ic ss ds (by decide) sep
  have combined:=execute_sequence (program (args l k)) transfer {s with pc:=0} g o _ _ ea.1 ea.2.1 ex
  have get0:=execute_keeps_index transfer 0 _ {g with pc:=0} o (by unfold programKeepsIndex;decide) ex
  have get2:=execute_keeps_index transfer 2 _ {g with pc:=0} o (by unfold programKeepsIndex;decide) ex
  have gm : g.memory=s.memory:=run_memory _ _
  have gr : g.registers=s.registers:=run_reals _ _
  have bigh (j : Fin 4) (i : ℕ) : 32 ≤ bank j i:=by unfold bank;omega
  have ri (i : ℕ) (big : 32 ≤ i) : o.indices i=g.indices i:=idx i (by omega)
  have rr (i : ℕ) (big : 32 ≤ i) : o.registers i=s.registers i:=
    (reg i (by omega)).trans (congrFun gr i)
  refine ⟨_,?_,halted_sequence _ _ _ halt,⟨rfl,get0.trans off,get2.trans st,?_,?_,?_,?_⟩,?_⟩
  · rw [show 6*NLALiteralInputCopy.length d+19=(args l k).length+1+(6*len+3) by
      change 6*len+19=15+1+(6*len+3);omega]
    exact combined
  · intro i;exact (rr _ (bigh _ _)).trans (clean.reals i)
  · intro i
    change o.indices (bank k i)=(initialState d X δ).indices i
    rw [ri _ (bigh _ _)]
    cases i with
    | zero => exact ord
    | succ i =>
      have ne0 : bank k (i+1)≠bank k 0:=by simp
      rw [high _ (bigh _ _) ne0,clean.indices];simp [initialState]
  · intro i
    change o.memory (dst+4*i)=(initialState d X δ).memory i
    by_cases h : i<len
    · have value:=word i h
      rw [gm] at value
      have loc : src+i*4=a+l.val+4*(ptr+i):=by dsimp [src];ring
      rw [loc,literal i h] at value
      simpa only [Nat.mul_comm i 4] using value
    · have untouched:=frame (dst+4*i) (by intro j hj;omega)
      rw [untouched,gm,clean.memory,NLALiteralInputCopy.initial_beyond d X δ i (by omega)]
  · intro b hb
    exact (frame b (fun j _=>by simpa only [Nat.mul_comm j 4] using hb j)).trans (congrFun gm b)
  · intro j hj
    refine ⟨?_,?_,?_⟩
    · intro i
      have ext:=frame (a+j.val+4*i) (fun u _=>by
        simpa [dst,Nat.mul_comm u 4] using (different_class j k hj a i u).symm)
      exact ext.trans (congrFun gm _)
    · intro i;exact (ri _ (bigh j i)).trans (high _ (bigh j i) (otherBank j k hj i 0))
    · intro i;exact rr _ (bigh j i)

end NLARootAssemblyPrivateDescent
end
