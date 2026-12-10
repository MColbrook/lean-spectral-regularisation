module

public import SpectralRegularisation.Implementation.RootBatchDirectoryNaturalFieldWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

def storeNatTail (src : ℕ) : Program :=[.indexToReal 132605 src 1,.write 5 132605 2,.halt]
def storeNatField (off src : ℕ) :=sequenceProgram (program (addressField off)) (storeNatTail src)
def storeNatFields : List (ℕ×ℕ)→Program
  | []=>[.halt]
  | (off,port)::xs=>sequenceProgram (storeNatField off port) (storeNatFields xs)

theorem store_natural_field (a : MachineState) (pc : a.pc=0) (off port : ℕ) (hi : 132700≤port) :
    ∃ f,execute (storeNatField off port) 5 a=some f ∧ Halted (storeNatField off port) f ∧
      f.memory (a.indices 133005+off)=(a.indices port:ℝ) ∧
      (∀ x,x≠a.indices 133005+off → f.memory x=a.memory x) ∧
      (∀ k,132700≤k → f.indices k=a.indices k) ∧ (∀ k,132700≤k → f.registers k=a.registers k) ∧
      f.indices 31=a.indices 31 := by
  obtain ⟨ex,hh,_⟩:=NLANaturalIndexCode.program_correct (addressField off) a pc
  let c:={run (addressField off) a with pc:=0}
  let g:={c with
    pc:=2
    registers:=Function.update c.registers 132605 (c.indices port:ℝ)
    memory:=Function.update c.memory (c.indices 5) (c.indices port:ℝ)}
  have step : execute (storeNatTail port) 2 c=some g:=by simp [execute,DeterministicSpectralRegularisation.step,storeNatTail,c,g]
  have stop : Halted (storeNatTail port) g:=rfl
  have ptr : c.indices 5=a.indices 133005+off:=by simp [c,run,addressField,applyAssignment,destination,value]
  have high (k : ℕ) (large : 132700≤k) : c.indices k=a.indices k:=by
    have e : k≠5:=by omega
    have d : k≠132602:=by omega
    simp [c,run,addressField,applyAssignment,destination,value,Function.update_of_ne e,Function.update_of_ne d]
  have orig : c.memory=a.memory:=run_memory _ _
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ ex hh step,halted_sequence _ _ _ stop,?_,?_,high,?_,?_⟩
  · change g.memory _=_;simp [g,ptr,high port hi]
  · intro x h;change g.memory x=_;simp [g,ptr,Function.update_of_ne h,orig]
  · intro k large;change g.registers k=_
    have ne : k≠132605:=by omega
    simp only [g,Function.update_of_ne ne];exact congrFun (run_reals (addressField off) a) k
  · change c.indices 31=_;simp [c,run,addressField,applyAssignment,destination,value]

theorem store_natural_directory (xs : List (ℕ×ℕ)) (a : MachineState) (pc : a.pc=0)
    (unique : (xs.map Prod.fst).Nodup) (ports : ∀ x∈xs,132700≤x.2) :
    ∃ f,execute (storeNatFields xs) (6*xs.length) a=some f ∧ Halted (storeNatFields xs) f ∧
      (∀ x∈xs,f.memory (a.indices 133005+x.1)=(a.indices x.2:ℝ)) ∧
      (∀ j,(∀ x∈xs,j≠a.indices 133005+x.1) → f.memory j=a.memory j) ∧
      (∀ k,132700≤k → f.indices k=a.indices k) ∧ (∀ k,132700≤k → f.registers k=a.registers k) ∧
      f.indices 31=a.indices 31 := by
  induction xs generalizing a with
  | nil => refine ⟨a,rfl,?_,by simp,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,rfl⟩;simp [Halted,storeNatFields,pc]
  | cons e xs ih =>
    rcases e with ⟨off,port⟩
    have uq : off∉xs.map Prod.fst ∧ (xs.map Prod.fst).Nodup:=List.nodup_cons.mp (by simpa using unique)
    obtain ⟨g,ex,hh,word,keep,ix,reg,ft⟩:=store_natural_field a pc off port (ports (off,port) (by simp))
    let c:={g with pc:=0}
    obtain ⟨f,go,stop,words,old,high,rr,top⟩:=ih c rfl uq.2 (fun x hx=>ports x (by simp [hx]))
    have addr : c.indices 133005=a.indices 133005:=ix _ (by decide)
    have run:=execute_sequence _ _ _ _ _ _ _ ex hh go
    refine ⟨_,?_,halted_sequence _ _ _ stop,?_,?_,?_,?_,top.trans ft⟩
    · have time : 6*((off,port)::xs).length=5+1+6*xs.length:=by simp;omega
      rw [time];exact run
    · intro x hx;rcases List.mem_cons.mp hx with eq|rest
      · subst x;change f.memory (a.indices 133005+off)=_
        apply Eq.trans (old _ _) word;intro y hy
        rw [addr];intro equal;have same : off=y.1:=by omega
        exact uq.1 (List.mem_map.mpr ⟨y,hy,same.symm⟩)
      · have w:=words x rest;rw [addr] at w
        exact w.trans (congrArg (fun v : ℕ=>(v:ℝ)) (ix x.2 (ports x (by simp [rest]))))
    · intro x hx
      apply Eq.trans (old x _) (keep x (hx (off,port) (by simp)));intro y hy;rw [addr];exact hx y (by simp [hy])
    · intro k hk;exact (high k hk).trans (ix k hk)
    · intro k hk;exact (rr k hk).trans (reg k hk)
end NLARootBatch.Packed
end
