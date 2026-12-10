module

public import SpectralRegularisation.Implementation.RootBatchReferenceHeapLinkMeaningWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode

def copyHeapLink:Program:=[
  .indexSub 190370 190365 183048 1,.indexSub 190370 190370 181220 2,.indexAdd 190371 190370 190370 3,
  .indexAdd 190371 190371 183048 4,.indexAdd 190371 190362 190371 5,.read 190371 190371 6,
  .indexAdd 190370 190362 190370 7,.write 190370 190371 8,.halt]
def linkCopied (a:MachineState):MachineState:=
  let one:=a.indices 183048
  let p:=a.indices 190365-one
  let i:=p-a.indices 181220
  let B:=a.indices 190362
  let j:=i+i+one
  let v:=a.memory (B+j)
  let i0:=Function.update (Function.update a.indices 190370 p) 190370 i
  let i1:=Function.update (Function.update (Function.update i0 190371 (i+i)) 190371 j) 190371 (B+j)
  { a with
    pc:=8
    indices:=Function.update i1 190370 (B+i)
    registers:=Function.update a.registers 190371 v
    memory:=Function.update a.memory (B+i) v}

theorem copy_heap_link (a:MachineState) (pc:a.pc=0) (one:a.indices 183048=1):
    let i:=a.indices 190365-1-a.indices 181220
    let B:=a.indices 190362
    ∃ f,execute copyHeapLink 8 a=some f ∧ Halted copyHeapLink f ∧
      f.memory=Function.update a.memory (B+i) (a.memory (B+(i+i+1))) ∧
      (∀ k,k≠190370 → k≠190371 → f.indices k=a.indices k) ∧ ∀ k,k≠190371 → f.registers k=a.registers k:=by
  intro i B;refine ⟨linkCopied a,?_,rfl,?_,?_,?_⟩
  · simp [execute,step,copyHeapLink,linkCopied,pc,Function.update_apply]
  · simp [linkCopied,one,i,B]
  · intro k k1 k2;simp [linkCopied,Function.update_apply,k1,k2]
  · intro k k2;simp [linkCopied,Function.update_apply,k2]

def heapBuilderChanges:List ℕ:=[181220,183048,190370,190371]
def FilledHeapLinks (P B:ℕ) (a:MachineState) (j:ℕ) (s:MachineState):Prop:=
  (∀ i,P-j ≤ i → i<P → s.memory (B+i)=s.memory (B+(i+i+1))) ∧
  (∀ z,z<B+(P-j) ∨ B+P≤z → s.memory z=a.memory z) ∧
  (∀ k,k∉heapBuilderChanges → s.indices k=a.indices k) ∧
  ∀ k,k≠190371 → s.registers k=a.registers k

theorem heap_link_step (P B:ℕ) (a:MachineState) (size:a.indices 190365=P) (dst:a.indices 190362=B):
    StepContract copyHeapLink (P-1) (FilledHeapLinks P B a) (fun _=>8):=by
  intro j more s atJ hist
  obtain ⟨before,rest,ix,rx⟩:=hist
  obtain ⟨f,run,halt,mem,index,reg⟩:=copy_heap_link s atJ.pc atJ.one
  let i:=P-1-j
  have ip:0 < i:=by dsimp [i];omega
  have ival:P-(j+1)=i:=by dsimp [i];omega
  have high:P-j=i+1:=by dsimp [i];omega
  rw [(ix _ (by decide)).trans size,(ix _ (by decide)).trans dst,atJ.number] at mem
  change f.memory=Function.update s.memory (B+i) (s.memory (B+(i+i+1))) at mem
  refine ⟨_,_,run,halt,(index _ (by decide) (by decide)).trans atJ.number,
    (index _ (by decide) (by decide)).trans atJ.count,(index _ (by decide) (by decide)).trans atJ.one,?_,le_rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro z lo up;change f.memory (B+z)=f.memory (B+(z+z+1))
    rw [mem,Function.update_of_ne (show B+(z+z+1)≠B+i by omega)]
    by_cases same:z=i
    · subst z;rw [Function.update_self]
    · rw [Function.update_of_ne (show B+z≠B+i by omega)];exact before z (by omega) up
  · intro z out;change f.memory z=a.memory z;rw [mem,Function.update_of_ne (show z≠B+i by omega)]
    exact rest _ (by omega)
  · intro k outside
    have h:k≠181220:=by intro eq;subst k;exact outside (by decide)
    have h1:k≠190370:=by intro eq;subst k;exact outside (by decide)
    have h2:k≠190371:=by intro eq;subst k;exact outside (by decide)
    exact (after_group_index_frame _ _ h).trans ((index _ h1 h2).trans (ix _ outside))
  · intro k out;exact (reg k out).trans (rx k out)
end NLARootBatch.MomentGeometry
end
