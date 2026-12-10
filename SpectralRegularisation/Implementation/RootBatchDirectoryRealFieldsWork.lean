module

public import SpectralRegularisation.Implementation.RootBatchDirectoryNaturalFieldWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

def readRealField (off dst : ℕ) :=sequenceProgram (program (addressField off)) [.read dst 5 1,.halt]
def readRealFields : List (ℕ×ℕ)→Program
  | []=>[.halt]
  | (off,dst)::xs=>sequenceProgram (readRealField off dst) (readRealFields xs)

theorem transfer_real_field (a : MachineState) (pc : a.pc=0) (off dst : ℕ) :
    ∃ f,execute (readRealField off dst) 4 a=some f ∧ Halted (readRealField off dst) f ∧
      f.registers dst=a.memory (a.indices 133005+off) ∧ f.memory=a.memory ∧
      (∀ k,132700≤k → f.indices k=a.indices k) ∧
      (∀ k,k≠dst → f.registers k=a.registers k) ∧ f.indices 31=a.indices 31 := by
  obtain ⟨ex,h,_⟩:=NLANaturalIndexCode.program_correct (addressField off) a pc
  let c:={run (addressField off) a with pc:=0}
  let g:={c with pc:=1,registers:=Function.update c.registers dst (c.memory (c.indices 5))}
  have step : execute [.read dst 5 1,.halt] 1 c=some g:=by simp [execute,DeterministicSpectralRegularisation.step,g,c]
  have hh : Halted [.read dst 5 1,.halt] g:=rfl
  have ptr : c.indices 5=a.indices 133005+off:=by simp [c,run,addressField,applyAssignment,destination,value]
  have mem : c.memory=a.memory:=run_memory _ _
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ ex h step,halted_sequence _ _ _ hh,?_,mem,?_,?_,?_⟩
  · change g.registers dst=_;simp [g,ptr,mem]
  · intro k hk;change c.indices k=_
    have e : k≠5:=by omega
    have d : k≠132602:=by omega
    simp [c,run,addressField,applyAssignment,destination,value,Function.update_of_ne e,Function.update_of_ne d]
  · intro k hk;change g.registers k=_
    simp only [g,Function.update_of_ne hk];exact congrFun (run_reals (addressField off) a) k
  · change c.indices 31=_;simp [c,run,addressField,applyAssignment,destination,value]

theorem transfer_real_fields (xs : List (ℕ×ℕ)) (a : MachineState) (pc : a.pc=0)
    (unique : (xs.map Prod.snd).Nodup) :
    ∃ f,execute (readRealFields xs) (5*xs.length) a=some f ∧ Halted (readRealFields xs) f ∧
      (∀ x∈xs,f.registers x.2=a.memory (a.indices 133005+x.1)) ∧ f.memory=a.memory ∧
      (∀ k,132700≤k → f.indices k=a.indices k) ∧
      (∀ k,k∉xs.map Prod.snd → f.registers k=a.registers k) ∧ f.indices 31=a.indices 31 := by
  induction xs generalizing a with
  | nil =>
    refine ⟨a,rfl,?_,by simp,rfl,fun _ _=>rfl,fun _ _=>rfl,rfl⟩;simp [Halted,readRealFields,pc]
  | cons x xs ih =>
    rcases x with ⟨off,dst⟩
    have uq : dst∉xs.map Prod.snd ∧ (xs.map Prod.snd).Nodup:=List.nodup_cons.mp (by simpa using unique)
    obtain ⟨g,ex,hh,val,mem,ix,regs,ft⟩:=transfer_real_field a pc off dst
    let c:={g with pc:=0}
    obtain ⟨f,tail,stop,slots,old,high,unwritten,top⟩:=ih c rfl uq.2
    have run:=execute_sequence _ _ _ _ _ _ _ ex hh tail
    have cm : c.memory=a.memory:=mem
    have addr : c.indices 133005=a.indices 133005:=ix _ (by decide)
    refine ⟨_,?_,halted_sequence _ _ _ stop,?_,old.trans mem,?_,?_,top.trans ft⟩
    · have time : 5*((off,dst)::xs).length=4+1+5*xs.length:=by simp;omega
      rw [time];exact run
    · intro x hx;rcases List.mem_cons.mp hx with eq|rest
      · subst x;exact (unwritten dst uq.1).trans val
      · rw [←cm,←addr];exact slots x rest
    · intro k hk;exact (high k hk).trans (ix k hk)
    · intro k hk
      have ne : k≠dst:=by intro eq;subst k;exact hk (by simp)
      have ni : k∉xs.map Prod.snd:=by intro h;exact hk (by simp [h])
      exact (unwritten k ni).trans (regs k ne)
end NLARootBatch.Packed
end
