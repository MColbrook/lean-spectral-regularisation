module

public import SpectralRegularisation.Implementation.RootBatchDirectoryStoreFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

def storeRealField (off src : ℕ) := sequenceProgram (program (addressField off)) [.write 5 src 1,.halt]
def storeRealFields : List (ℕ×ℕ)→Program
  | []=>[.halt]
  | (off,port)::xs=>sequenceProgram (storeRealField off port) (storeRealFields xs)

theorem store_real_field (a : MachineState) (pc : a.pc=0) (off port : ℕ) :
    ∃ f,execute (storeRealField off port) 4 a=some f ∧ Halted (storeRealField off port) f ∧
      f.memory (a.indices 133005+off)=a.registers port ∧
      (∀ x,x≠a.indices 133005+off → f.memory x=a.memory x) ∧
      (∀ k,132700≤k → f.indices k=a.indices k) ∧ f.registers=a.registers ∧ f.indices 31=a.indices 31 := by
  obtain ⟨ex,hh,_⟩:=NLANaturalIndexCode.program_correct (addressField off) a pc
  let c:={run (addressField off) a with pc:=0}
  let g:={c with pc:=1,memory:=Function.update c.memory (c.indices 5) (c.registers port)}
  have step : execute [.write 5 port 1,.halt] 1 c=some g:=by simp [execute,DeterministicSpectralRegularisation.step,c,g]
  have stop : Halted [.write 5 port 1,.halt] g:=rfl
  have ptr : c.indices 5=a.indices 133005+off:=by simp [c,run,addressField,applyAssignment,destination,value]
  have mem : c.memory=a.memory:=run_memory _ _
  have rr : c.registers=a.registers:=run_reals _ _
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ ex hh step,halted_sequence _ _ _ stop,?_,?_,?_,rr,?_⟩
  · change g.memory _=_;simp [g,ptr,rr]
  · intro x h;change g.memory x=_;simp [g,ptr,Function.update_of_ne h,mem]
  · intro k hk;change c.indices k=_
    have ne : k≠132602:=by omega
    have e : k≠5:=by omega
    simp [c,run,addressField,applyAssignment,destination,value,Function.update_of_ne e,Function.update_of_ne ne]
  · change c.indices 31=_;simp [c,run,addressField,applyAssignment,destination,value]

theorem store_real_directory (xs : List (ℕ×ℕ)) (a : MachineState) (pc : a.pc=0)
    (unique : (xs.map Prod.fst).Nodup) (ports : ∀ x∈xs,132700≤x.2) :
    ∃ f,execute (storeRealFields xs) (5*xs.length) a=some f ∧ Halted (storeRealFields xs) f ∧
      (∀ x∈xs,f.memory (a.indices 133005+x.1)=a.registers x.2) ∧
      (∀ j,(∀ x∈xs,j≠a.indices 133005+x.1) → f.memory j=a.memory j) ∧
      (∀ k,132700≤k → f.indices k=a.indices k) ∧ (∀ k,132700≤k → f.registers k=a.registers k) ∧
      f.indices 31=a.indices 31 := by
  induction xs generalizing a with
  | nil => refine ⟨a,rfl,?_,by simp,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,rfl⟩;simp [Halted,storeRealFields,pc]
  | cons e xs ih =>
    rcases e with ⟨off,port⟩
    have uq : off∉xs.map Prod.fst ∧ (xs.map Prod.fst).Nodup:=List.nodup_cons.mp (by simpa using unique)
    obtain ⟨g,ex,hh,word,keep,ix,reg,ft⟩:=store_real_field a pc off port
    let c:={g with pc:=0}
    obtain ⟨f,go,stop,words,old,high,rr,top⟩:=ih c rfl uq.2 (fun x hx=>ports x (by simp [hx]))
    have addr : c.indices 133005=a.indices 133005:=ix _ (by decide)
    have run:=execute_sequence _ _ _ _ _ _ _ ex hh go
    refine ⟨_,?_,halted_sequence _ _ _ stop,?_,?_,?_,?_,top.trans ft⟩
    · have time : 5*((off,port)::xs).length=4+1+5*xs.length:=by simp;omega
      rw [time];exact run
    · intro x hx;rcases List.mem_cons.mp hx with eq|rest
      · subst x;change f.memory (a.indices 133005+off)=_
        apply Eq.trans (old _ _) word;intro y hy
        rw [addr];intro equal;have same : off=y.1:=by omega
        exact uq.1 (List.mem_map.mpr ⟨y,hy,same.symm⟩)
      · have w:=words x rest;rw [addr] at w
        exact w.trans (congrFun reg x.2)
    · intro x hx
      apply Eq.trans (old x _) (keep x (hx (off,port) (by simp)));intro y hy;rw [addr];exact hx y (by simp [hy])
    · intro k hk;exact (high k hk).trans (ix k hk)
    · intro k hk;exact (rr k hk).trans (congrFun reg k)
end NLARootBatch.Packed
end
