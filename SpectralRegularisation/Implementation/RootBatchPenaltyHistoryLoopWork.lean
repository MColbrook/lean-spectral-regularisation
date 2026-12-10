module

public import SpectralRegularisation.Implementation.RootBatchPenaltyRecordWork
public import SpectralRegularisation.Implementation.RootBatchPackedSignScanControlWork

@[expose] public section

/-! Traverse all retained history records. The accumulator receives
the exact complex contributions and no memory writes occur. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLARootBatch.Log NLARootBatch.Packed

def historyCode := Scan.code 131111 131119 recordCode
def historyContribution (a : MachineState) (j : ℕ) :=
  let n:=a.indices 131100
  let base:=a.indices 131110
  ∑ i∈Finset.range j,pairTerm (storedTerm n (recordBase n base i) a.memory)
    (atReal n (a.indices 131112) a) (atReal n (a.indices 131113) a)

structure History (a s : MachineState) (j : ℕ) : Prop where
  pos : s.indices 131111=j
  atRecord : s.indices 131110=recordBase (a.indices 131100) (a.indices 131110) j
  old : s.memory=a.memory
  accu : csum s=csum a+historyContribution a j
  ix : ∀ i,(i<131102 ∨ i=131112 ∨ i=131113 ∨ i=131114 ∨ 131118 ≤ i) → s.indices i=a.indices i
  rg : ∀ i,(i<131101 ∨ 131122 ≤ i) → s.registers i=a.registers i

theorem history_next {a s : MachineState} {j : ℕ} (h : History a s j)
    (stride : a.indices 131114=6*a.indices 131100+2) :
    ∃ t f,execute recordCode t {s with pc:=0}=some f ∧ Halted recordCode f ∧
      t≤16*a.indices 131100+35 ∧ History a f (j+1) := by
  let m:={s with pc:=0}
  obtain ⟨t,f,ex,hf,ct,acc,ptr,idx,mem,ix,reg⟩:=one_pending m rfl
  have n : m.indices 131100=a.indices 131100:=h.ix 131100 (by decide)
  have old : m.memory=a.memory:=h.old
  have pu : m.indices 131112=a.indices 131112:=h.ix 131112 (by decide)
  have pv : m.indices 131113=a.indices 131113:=h.ix 131113 (by decide)
  have u : atReal (a.indices 131100) (m.indices 131112) m=atReal (a.indices 131100) (a.indices 131112) a:=by
    funext j;change m.memory (m.indices 131112+j.val)=a.memory (a.indices 131112+j.val);rw [pu,old]
  have v : atReal (a.indices 131100) (m.indices 131113) m=atReal (a.indices 131100) (a.indices 131113) a:=by
    funext j;change m.memory (m.indices 131113+j.val)=a.memory (a.indices 131113+j.val);rw [pv,old]
  have atR : m.indices 131110=recordBase (a.indices 131100) (a.indices 131110) j:=h.atRecord
  have pos : m.indices 131111=j:=h.pos
  have st : m.indices 131114=6*a.indices 131100+2:=(h.ix 131114 (by decide)).trans stride
  refine ⟨t,f,ex,hf,by simpa only [n] using ct,idx.trans (congrArg (·+1) pos),?_,mem.trans old,?_,
    fun i hi=>(ix i hi).trans (h.ix i hi),fun i hi=>(reg i hi).trans (h.rg i hi)⟩
  · rw [ptr,atR,st];simp [recordBase,Nat.mul_add,Nat.add_assoc]
  · have c : csum m=csum a+historyContribution a j:=h.accu
    rw [n,atR,old,u,v,c] at acc
    simpa only [historyContribution,Finset.sum_range_succ,←add_assoc] using acc

theorem pending_history (a : MachineState) (pc : a.pc=0) (first : a.indices 131111=0)
    (stride : a.indices 131114=6*a.indices 131100+2) :
    ∃ t f,execute historyCode t a=some f ∧ Halted historyCode f ∧
      t≤a.indices 131119*(16*a.indices 131100+37)+1 ∧
      csum f=csum a+historyContribution a (a.indices 131119) ∧ f.memory=a.memory ∧
      (∀ i,(i<131102 ∨ i=131112 ∨ i=131113 ∨ i=131114 ∨ 131118 ≤ i) → f.indices i=a.indices i) ∧
      (∀ i,(i<131101 ∨ 131122 ≤ i) → f.registers i=a.registers i) := by
  let inv:=fun rem s=>∃ j,j+rem=a.indices 131119 ∧ History a s j
  have off (s : MachineState) (h : inv 0 s) : ¬s.indices 131111<s.indices 131119:=by
    obtain ⟨j,eq,pos⟩:=h;rw [pos.pos,pos.ix _ (by decide)];omega
  have advance (rem : ℕ) (s : MachineState) (h : inv (rem+1) s) :
      s.indices 131111<s.indices 131119 ∧ ∃ t f,execute recordCode t {s with pc:=0}=some f ∧ Halted recordCode f ∧
      t≤16*a.indices 131100+35 ∧ inv rem f:=by
    obtain ⟨j,eq,pos⟩:=h
    obtain ⟨t,f,ex,halt,c,next⟩:=history_next pos stride
    exact ⟨by rw [pos.pos,pos.ix _ (by decide)];omega,t,f,ex,halt,c,j+1,by omega,next⟩
  have start : History a a 0:=⟨first,by simp [recordBase],rfl,by simp [historyContribution],fun _ _=>rfl,fun _ _=>rfl⟩
  obtain ⟨t,f,ex,stop,c,j,eq,h⟩:=Scan.loop inv off advance (a.indices 131119) a ⟨0,by omega,start⟩
  have same : {a with pc:=0}=a:=by cases a;simp_all
  rw [same] at ex
  have final : j=a.indices 131119:=by omega
  rw [final] at h
  exact ⟨t,_,ex,stop,c,h.accu,h.old,h.ix,h.rg⟩

end NLARootBatch.Proxy
end
