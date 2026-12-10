module

public import SpectralRegularisation.Implementation.RootBatchReferenceLookupCellRangeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.GroupDriver NLANaturalIndexCode
def appendLabel:Program:=[.indexLiteral 190485 3 1,.indexAdd 190486 190436 181220 2,
  .indexMul 190486 190485 190486 3,.indexAdd 190486 114352 190486 4,.indexLiteral 190485 2 5,
  .indexAdd 190486 190486 190485 6,.read 190486 190486 7,.indexAdd 190486 190487 181220 8,.write 190486 190486 9,.halt]
def labelAppended (a:MachineState):MachineState:=
  let j:=a.indices 181220
  let i:=a.indices 190436+j
  let addr:=a.indices 114352+3*i
  let dst:=a.indices 190487+j
  let v:=a.memory (addr+2)
  let ii:=Function.update (Function.update (Function.update a.indices 190485 3) 190486 i) 190486 (3*i)
  let jj:=Function.update (Function.update (Function.update (Function.update ii 190486 addr) 190485 2) 190486 (addr+2)) 190486 dst
  {a with pc:=9,indices:=jj,registers:=Function.update a.registers 190486 v,memory:=Function.update a.memory dst v}
theorem append_label (a:MachineState) (pc:a.pc=0):
    ∃ f,execute appendLabel 9 a=some f ∧ Halted appendLabel f ∧
      f.memory=Function.update a.memory (a.indices 190487+a.indices 181220)
        (a.memory (a.indices 114352+3*(a.indices 190436+a.indices 181220)+2)) ∧
      (∀ k,k≠190485 → k≠190486 → f.indices k=a.indices k) ∧ ∀ k,k≠190486 → f.registers k=a.registers k:=by
  refine ⟨labelAppended a,?_,rfl,rfl,?_,?_⟩
  · simp [execute,step,appendLabel,labelAppended,pc,Function.update_apply]
  · intro k k1 k2;simp [labelAppended,Function.update_apply,k1,k2]
  · intro k h;simp [labelAppended,Function.update_apply,h]

def labelChanges:List ℕ:=[181220,183048,190485,190486]
def LabelPrefix (start src dst:ℕ) (a:MachineState) (j:ℕ) (s:MachineState):Prop:=
  (∀ i,i<j → s.memory (dst+i)=a.memory (src+3*(start+i)+2)) ∧
  (∀ z,z<dst ∨ dst+j≤z → s.memory z=a.memory z) ∧
  (∀ k,k∉labelChanges → s.indices k=a.indices k) ∧ ∀ k,k≠190486 → s.registers k=a.registers k

theorem label_append_step (start len src dst:ℕ) (a:MachineState)
    (low:a.indices 190436=start) (table:a.indices 114352=src) (output:a.indices 190487=dst)
    (room:src+3*(start+len)≤dst):
    StepContract appendLabel len (LabelPrefix start src dst a) (fun _=>9):=by
  intro j bound s atJ past
  obtain ⟨prior,away,ix,rx⟩:=past
  obtain ⟨f,ex,hf,mem,index,reg⟩:=append_label s atJ.pc
  rw [(ix _ (by decide)).trans low,(ix _ (by decide)).trans table,(ix _ (by decide)).trans output,atJ.number,
    away _ (Or.inl (by omega))] at mem
  refine ⟨_,_,ex,hf,(index _ (by decide) (by decide)).trans atJ.number,(index _ (by decide) (by decide)).trans atJ.count,
    (index _ (by decide) (by decide)).trans atJ.one,?_,le_rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro i lt;change f.memory (dst+i)=_;rw [mem]
    rcases Nat.eq_or_lt_of_le (show i≤j by omega) with same|less
    · subst i;exact Function.update_self _ _ _
    · rw [Function.update_of_ne (show dst+i≠dst+j by omega)];exact prior i less
  · intro z outside;change f.memory z=_;rw [mem,Function.update_of_ne (show z≠dst+j by omega)];exact away _ (by omega)
  · intro k good
    have c:k≠181220:=by intro e;subst k;exact good (by decide)
    have p:k≠190485:=by intro e;subst k;exact good (by decide)
    have v:k≠190486:=by intro e;subst k;exact good (by decide)
    exact (after_group_index_frame _ _ c).trans ((index _ p v).trans (ix _ good))
  · intro k ok;exact (reg k ok).trans (rx k ok)
end NLARootBatch.MomentGeometry
end
