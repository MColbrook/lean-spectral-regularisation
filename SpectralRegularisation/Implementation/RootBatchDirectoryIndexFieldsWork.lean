module

public import SpectralRegularisation.Implementation.RootBatchDirectoryNaturalFieldWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def decodeFields : List (ℕ×ℕ)→Program
  | []=>[.halt]
  | (offset,dest)::xs=>sequenceProgram (readNaturalField offset dest) (decodeFields xs)

def fieldClock (q : ℕ→ℕ) (x : ℕ×ℕ) := 11*Nat.clog 2 (q x.1+1)+17

/-- Read index-valued entries from the group's stored descriptor. Every index
comes from its real word, using the binary decoder, and each cost is charged
at the magnitude of that word. Overwriting the descriptor base is excluded. -/
theorem decode_directory_fields (xs : List (ℕ×ℕ)) (a : MachineState) (pc : a.pc=0) (q : ℕ→ℕ)
    (unique : (xs.map Prod.snd).Nodup)
    (ports : ∀ x∈xs,132700≤x.2 ∧ x.2≠133005)
    (input : ∀ x∈xs,a.memory (a.indices 133005+x.1)=(q x.1:ℝ)) :
    ∃ t f,execute (decodeFields xs) t a=some f ∧ Halted (decodeFields xs) f ∧ t≤(xs.map (fieldClock q)).sum ∧
      (∀ x∈xs,f.indices x.2=q x.1) ∧ f.memory=a.memory ∧
      (∀ k,132700≤k → k∉xs.map Prod.snd → f.indices k=a.indices k) ∧
      (∀ k,132700≤k → f.registers k=a.registers k) ∧ f.indices 31=a.indices 31 := by
  induction xs generalizing a with
  | nil =>
    refine ⟨0,a,rfl,?_,by simp,by simp,rfl,fun _ _ _=>rfl,fun _ _=>rfl,rfl⟩
    simp [Halted,decodeFields,pc]
  | cons elt xs ih =>
    rcases elt with ⟨off,dst⟩
    have uq : dst∉xs.map Prod.snd ∧ (xs.map Prod.snd).Nodup:=List.nodup_cons.mp (by simpa using unique)
    have head:=ports (off,dst) (by simp)
    obtain ⟨t,g,ex,hh,cost,write,mem,ix,regs,front⟩:=decode_natural_field a pc off dst (q off) head.1 (input (off,dst) (by simp))
    let c:={g with pc:=0}
    have base : c.indices 133005=a.indices 133005:=ix _ (by decide) (Ne.symm head.2)
    have cm : c.memory=a.memory:=mem
    obtain ⟨u,f,tail,ht,time,words,old,untouched,rr,top⟩:=ih c rfl uq.2 (fun x hx=>ports x (by simp [hx]))
      (fun x hx=>by rw [cm,base];exact input x (by simp [hx]))
    refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hh tail,halted_sequence _ _ _ ht,?_,?_,old.trans cm,?_,?_,top.trans front⟩
    · simp only [List.map_cons,List.sum_cons,fieldClock];omega
    · intro x hx;rcases List.mem_cons.mp hx with eq|rest
      · subst x;exact (untouched dst head.1 uq.1).trans write
      · exact words x rest
    · intro k hk notin
      have nhead : k≠dst:=by intro h;subst k;exact notin (by simp)
      have ntail : k∉xs.map Prod.snd:=by intro h;exact notin (by simp [h])
      exact (untouched k hk ntail).trans (ix k hk nhead)
    · intro k hk;exact (rr k hk).trans (regs k hk)
end NLARootBatch.Packed
end
