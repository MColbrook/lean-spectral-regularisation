module

public import SpectralRegularisation.Implementation.RootBatchReferenceLowerPositionWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCountedGroupsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver

def heapProbe:Program:=[
  .indexAdd 190360 190360 190360 1,.indexAdd 190363 190362 190360 2,.read 190363 190363 3,
  .branchLT 190363 190361 4 5,.indexLiteral 190364 1 6,.indexLiteral 190364 0 6,
  .indexAdd 190360 190360 190364 7,.halt]

def finishedProbe (a:MachineState) (right:Bool):MachineState:=
  let node:=a.indices 190360+a.indices 190360
  let addr:=a.indices 190362+node
  let bit:ℕ:=if right then 1 else 0
  let ix:=Function.update (Function.update a.indices 190360 node) 190363 addr
  { a with
    pc:=7
    indices:=Function.update (Function.update ix 190364 bit) 190360 (node+bit)
    registers:=Function.update a.registers 190363 (a.memory addr)}

theorem heap_probe (a:MachineState) (pc:a.pc=0):
    let node:=a.indices 190360
    let sep:=a.memory (a.indices 190362+(node+node))
    ∃ f,execute heapProbe 6 a=some f ∧ Halted heapProbe f ∧ f.memory=a.memory ∧
      f.indices 190360=node+node+(if sep<a.registers 190361 then 1 else 0) ∧
      (∀ k,k∉[190360,190363,190364] → f.indices k=a.indices k) ∧
      ∀ k,k≠190363 → f.registers k=a.registers k:=by
  intro node sep
  let right:=decide (sep<a.registers 190361)
  refine ⟨finishedProbe a right,?_,rfl,rfl,?_,?_,?_⟩
  · by_cases h:a.memory (a.indices 190362+(a.indices 190360+a.indices 190360))<a.registers 190361 <;>
      simp [execute,step,heapProbe,pc,finishedProbe,right,sep,node,h,Function.update_apply]
  · simp [finishedProbe,right,sep,node]
  · intro k outside;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside
    simp [finishedProbe,Function.update_apply,outside.1,outside.2.1,outside.2.2]
  · intro k outside;simp [finishedProbe,Function.update_apply,outside]

def HeapKeys (H B:ℕ) (keys:ℕ→ℝ) (mem:ℕ→ℝ):Prop:=
  ∀ level,level≤H → ∀ j,j<2^level → mem (B+(2^level+j))=keys ((j+1)*2^(H-level)-1)

def heapChanges:List ℕ:=[181220,183048,190360,190363,190364]
structure HeapCursor (H B:ℕ) (keys:ℕ→ℝ) (z:ℝ) (a:MachineState) (level:ℕ) (s:MachineState):Prop where
  node:∃ j,j<2^level ∧ s.indices 190360=2^level+j ∧
      lowerPosition keys z H 0=lowerPosition keys z (H-level) (j*2^(H-level))
  memory:s.memory=a.memory
  indexFrame:∀ k,k∉heapChanges → s.indices k=a.indices k
  realFrame:∀ k,k≠190363 → s.registers k=a.registers k

theorem heap_cursor_step (H:ℕ) (keys:ℕ→ℝ) (a:MachineState)
    (table:HeapKeys H (a.indices 190362) keys a.memory):
    StepContract heapProbe H (HeapCursor H (a.indices 190362) keys (a.registers 190361) a) (fun _=>6):=by
  intro level more s atJ info
  obtain ⟨j,small,node,inv⟩:=info.node
  let r:=H-(level+1)
  have diff:H-level=r+1:=by dsimp [r];omega
  let w:ℕ:=2^r
  have step:2^(H-level)=w+w:=by rw [diff,pow_succ];dsimp [w];omega
  have base:s.indices 190362=a.indices 190362:=info.indexFrame _ (by decide)
  have target:s.registers 190361=a.registers 190361:=info.realFrame _ (by decide)
  let j2:=j+j
  have child:j2<2^(level+1):=by rw [pow_succ];dsimp [j2];omega
  have addr:s.indices 190360+s.indices 190360=2^(level+1)+j2:=by rw [node,pow_succ];dsimp [j2];omega
  have pivot:s.memory (s.indices 190362+(s.indices 190360+s.indices 190360))=
      keys (j*2^(H-level)+w-1):=by
    rw [info.memory,base,addr,table (level+1) more j2 child]
    congr 1;change (j+j+1)*w-1=j*2^(H-level)+w-1
    rw [step];ring_nf
  obtain ⟨f,ex,hh,memory,route,ix,rx⟩:=heap_probe s atJ.pc
  refine ⟨6,f,ex,hh,(ix _ (by decide)).trans atJ.number,(ix _ (by decide)).trans atJ.count,
    (ix _ (by decide)).trans atJ.one,?_,le_rfl⟩
  refine ⟨?_,memory.trans info.memory,?_,?_⟩
  · rw [pivot,target,addr] at route
    rw [diff,lowerPosition] at inv
    have baseEq:j*2^(r+1)=j2*w:=by dsimp [j2,w];rw [pow_succ];ring
    rw [baseEq] at inv
    have pEq:j*2^(H-level)=j2*w:=by rw [diff];exact baseEq
    rw [pEq] at route
    by_cases cmp:keys (j2*w+w-1)<a.registers 190361
    · refine ⟨j2+1,by rw [pow_succ];dsimp [j2];omega,?_,?_⟩
      · rw [after_group_index_frame _ _ (by decide),route,if_pos cmp];omega
      · change lowerPosition keys (a.registers 190361) H 0=lowerPosition keys (a.registers 190361) r ((j2+1)*w)
        rw [Nat.add_mul,one_mul]
        simpa [w,cmp] using inv
    · refine ⟨j2,child,?_,?_⟩
      · rw [after_group_index_frame _ _ (by decide),route,if_neg cmp];omega
      · change lowerPosition keys (a.registers 190361) H 0=lowerPosition keys (a.registers 190361) r (j2*w)
        simpa [w,cmp] using inv
  · intro k no
    have cur:k≠181220:=by intro h;subst k;exact no (by decide)
    have keep:k∉[190360,190363,190364]:=by simp [heapChanges] at no;simp [*]
    exact (after_group_index_frame _ _ cur).trans ((ix k keep).trans (info.indexFrame k no))
  · intro k no;exact (rx k no).trans (info.realFrame k no)
end NLARootBatch.MomentGeometry
end
