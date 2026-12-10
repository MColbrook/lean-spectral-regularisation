module

public import SpectralRegularisation.Implementation.RootBatchRankLayoutWordsWork
public import SpectralRegularisation.Implementation.RootBatchCompactRankCopyBlockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.RankStorage
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def advanceCursor (len : ℕ) : List Assignment:=[.add 194074 194074 len]
def gatherBlocks : List Field→Program
  | []=>[.halt]
  | x::xs=>sequenceProgram (copyBlock x.1 194074 x.2) (sequenceProgram (program (advanceCursor x.2)) (gatherBlocks xs))
theorem gather_blocks (xs : List Field) (p : ℕ→ℕ)(v : ℕ→ℝ)(lim : ℕ)
    (bounds : ∀x∈xs,20 ≤ x.1 ∧ x.1 ≠ 194074 ∧ 20 ≤ x.2 ∧ x.2 ≠ 194074 ∧ p x.1+p x.2 ≤ lim)
    (a : MachineState)(pc : a.pc=0)(above : lim ≤ a.indices 194074)(old : ∀j,j < lim → a.memory j=v j)
    (exactPorts : ∀x∈xs,a.indices x.1=p x.1 ∧ a.indices x.2=p x.2) : let base:=a.indices 194074
    ∃t f,execute (gatherBlocks xs) t a=some f ∧ Halted (gatherBlocks xs) f ∧ t ≤ 6*gatherSize p xs+14*xs.length ∧
      gathered p v xs base f.memory ∧ f.indices 194074=base+gatherSize p xs ∧
      (∀j,j < base ∨ base+gatherSize p xs ≤ j → f.memory j=a.memory j) ∧
      (∀ i : ℕ, 20 ≤ i → i ≠ 194074 → f.indices i=a.indices i) ∧ ∀ i : ℕ, 9 ≤ i → f.registers i=a.registers i:=by
  induction xs generalizing a with
  | nil =>
    exact ⟨0,a,rfl,by simp [Halted,gatherBlocks,pc],by simp [gatherSize],trivial,by simp [gatherSize],fun _ _=>rfl,fun _ _ _=>rfl,fun _ _=>rfl⟩
  | cons x xs ih =>
    let base:=a.indices 194074
    have H:=bounds x (List.mem_cons_self ..)
    have S:=exactPorts x (List.mem_cons_self ..)
    obtain ⟨u,b,first,hb,uprice,raw,outer,ix,re⟩:=copy_block (src:=x.1) (dst:=194074) (len:=x.2) H.1 (by decide) H.2.2.1 a pc
      (Or.inr (by rw [S.1,S.2];exact H.2.2.2.2.trans above))
    rw [S.1,S.2] at raw
    rw [S.2] at uprice outer
    let mid : MachineState:={b with pc:=0}
    let inc:=advanceCursor x.2
    let c:=run inc mid
    obtain ⟨eg,hg,_⟩:=program_correct inc mid rfl
    let d : MachineState:={c with pc:=0}
    have dm : d.memory=b.memory:=run_memory _ _
    have dr : d.registers=b.registers:=run_reals _ _
    have next : d.indices 194074=base+p x.2:=by
      change (run (advanceCursor x.2) mid).indices 194074=_
      simp only [advanceCursor,run,applyAssignment,destination,value,Function.update_self]
      exact congrArg₂ Nat.add (ix _ (by decide)) ((ix _ H.2.2.1).trans S.2)
    have fix(i : ℕ)(hi : 20 ≤ i)(ne : i ≠ 194074) : d.indices i=a.indices i:=by
      change (run (advanceCursor x.2) mid).indices i=_
      simpa only [advanceCursor,run,applyAssignment,destination,value,Function.update_of_ne ne] using ix i hi
    have vv(j : ℕ)(hj : j < lim) : d.memory j=v j:=by rw [dm];exact (outer j (Or.inl (hj.trans_le above))).trans (old j hj)
    obtain ⟨w,f,remaining,halt,paid,rows,top,frame,ports,values⟩:=ih
      (fun z hz=>bounds z (List.mem_cons_of_mem _ hz)) d rfl (by rw [next];omega) vv (by
        intro z hz;have h:=bounds z (List.mem_cons_of_mem _ hz);have hp:=exactPorts z (List.mem_cons_of_mem _ hz)
        exact ⟨(fix _ h.1 h.2.1).trans hp.1,(fix _ h.2.2.1 h.2.2.2.1).trans hp.2⟩)
    rw [next] at rows top frame
    have tail:=execute_sequence _ _ _ _ _ _ _ eg hg remaining
    have entire:=execute_sequence _ _ _ _ _ _ _ first hb tail
    refine ⟨_,_,entire,halted_sequence _ _ _ (halted_sequence _ _ _ halt),?_,⟨?_,rows⟩,?_,?_,?_,?_⟩
    · change u+1+(1+1+w) ≤ 6*(p x.2+gatherSize p xs)+14*(xs.length+1);omega
    · intro j hj
      change f.memory (base+j)=_;rw [frame _ (Or.inl (by omega)),dm,raw _ hj];exact old _ (by have:=H.2.2.2.2;omega)
    · change f.indices 194074=base+(p x.2+gatherSize p xs);omega
    · intro j hj;change f.memory j=_;change j < base ∨ base+(p x.2+gatherSize p xs) ≤ j at hj
      rw [frame _ (by rcases hj with h|h;exact Or.inl (by omega);exact Or.inr (by omega)),dm]
      apply outer;change j < base ∨ base+p x.2 ≤ j;omega
    · intro i hi ne;exact (ports i hi ne).trans (fix i hi ne)
    · intro i hi;exact (values i hi).trans ((congrFun dr i).trans (re i hi))
end NLARootBatch.RankStorage
end
