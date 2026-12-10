module

public import SpectralRegularisation.Implementation.RootBatchWeightedOutputRowWork
public import SpectralRegularisation.Implementation.RootBatchActualGroupSweepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode NLARootBatch.Gather NLANodewiseQuotient

def assemblyScan := code 132752 132701 132758 assembleRow
def blockAddr (a : MachineState) (i : ℕ) := a.indices 31+2*i
def blockValue (a : MachineState) (i : ℕ) := (a.registers 132799:ℂ)*packedNumber (rowSnapshot a i)

structure BlockProgress (a : MachineState) (j : ℕ) (s : MachineState) : Prop where
  front : s.indices 31=a.indices 31
  ix : ∀ q : ℕ, 132700 ≤ q → q≠132752 → s.indices q=a.indices q
  gain : s.registers 132799=a.registers 132799
  old : ∀ x,x<a.indices 31 → s.memory x=a.memory x
  values : ∀ i<j,complexWord s.memory (blockAddr a i)=blockValue a i

theorem next_block_row {a s : MachineState} {rows j : ℕ} (cur : BlockProgress a j s) (jlt : j<rows) (idx : s.indices 132752=j)
    (inside : ∀ i<rows,∀ k : Fin 4,farProductAddr (rowSnapshot a i) k.val<a.indices 31) :
    ∃ f,execute assembleRow 28 {s with pc:=0}=some f ∧ Halted assembleRow f ∧
      BlockProgress a (j+1) (countedLoopBump (relocateState 1 f) 132752 132758 0) := by
  let c:={s with pc:=0}
  obtain ⟨f,ex,h,val,frame⟩:=assemble_row c rfl
  obtain ⟨ft,ix,regs⟩:=assembly_registers ex
  have addr : assemblyOut c=blockAddr a j:=by simp [assemblyOut,blockAddr,c,idx,cur.front]
  have source (k : Fin 4) : farProductAddr c k.val=farProductAddr (rowSnapshot a j) k.val:=by
    simp [farProductAddr,farRowBase,rowSnapshot,c,idx,cur.front,cur.ix 132700 (by decide) (by decide),cur.ix 132701 (by decide) (by decide)]
  have rv (k : Fin 4) : c.memory (farProductAddr c k.val)=a.memory (farProductAddr (rowSnapshot a j) k.val):=by
    rw [source];exact cur.old _ (inside j jlt k)
  have read : packedNumber c=packedNumber (rowSnapshot a j):=by
    apply Complex.ext
    · exact congrArg₂ (·-·) (rv 0) (rv 1)
    · exact congrArg₂ (·+·) (rv 2) (rv 3)
  have scalar : c.registers 132799=a.registers 132799:=cur.gain
  rw [addr,read,scalar] at val
  rw [addr] at frame
  refine ⟨f,ex,h,?_,?_,?_,?_,?_⟩
  · simpa [countedLoopBump,relocateState] using ft.trans cur.front
  · intro q hi ne;simpa [countedLoopBump,relocateState,Function.update_of_ne ne] using (ix q hi).trans (cur.ix q hi ne)
  · exact (regs _ (by decide)).trans cur.gain
  · intro x hx
    exact (frame x (by unfold blockAddr;omega) (by unfold blockAddr;omega)).trans (cur.old x hx)
  · intro i hi;by_cases eq : i=j
    · subst i;exact val
    · have outside : complexWord f.memory (blockAddr a i)=complexWord s.memory (blockAddr a i):=by
        apply Complex.ext <;> apply frame <;> unfold blockAddr <;> omega
      exact outside.trans (cur.values i (by omega))

theorem block_scan (a : MachineState) (pc : a.pc=0) (rows : ℕ) (dim : a.indices 132701=rows)
    (start : a.indices 132752=0) (one : a.indices 132758=1)
    (inside : ∀ i<rows,∀ k : Fin 4,farProductAddr (rowSnapshot a i) k.val<a.indices 31) :
    ∃ t f,execute assemblyScan t a=some f ∧ Halted assemblyScan f ∧ t≤30*rows+1 ∧
      f.indices 31=a.indices 31 ∧ (∀ i<rows,complexWord f.memory (blockAddr a i)=blockValue a i) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) := by
  have init : BlockProgress a 0 a:=⟨rfl,fun _ _ _=>rfl,rfl,fun _ _=>rfl,fun _ h=>False.elim (by omega)⟩
  have body (j : ℕ) (s : MachineState) (lt : j<rows) (_ : s.pc=0) (idx : s.indices 132752=j)
      (dim : s.indices 132701=rows) (one : s.indices 132758=1) (cur : BlockProgress a j s) :
      ∃ t b,execute assemblyScan t {s with pc:=1}=some b ∧ 30*j+t+2≤30*(j+1) ∧
        assemblyScan[b.pc]?=some (.indexAdd 132752 132752 132758 0) ∧ b.indices 132752=j ∧ b.indices 132701=rows ∧
        b.indices 132758=1 ∧ BlockProgress a (j+1) (countedLoopBump b 132752 132758 0) := by
    obtain ⟨f,ex,h,next⟩:=next_block_row cur lt idx inside
    obtain ⟨go,stop⟩:=kernel_execute 132752 132701 132758 assembleRow {s with pc:=1} f rfl 28 ex h
    obtain ⟨_,ix,_⟩:=assembly_registers ex
    exact ⟨_,_,go,by omega,stop,(ix _ (by decide)).trans idx,(ix _ (by decide)).trans dim,(ix _ (by decide)).trans one,next⟩
  obtain ⟨t,f,go,exit,_,_,_,pr,time⟩:=counted_by_cost assemblyScan 132752 132701 132758 0 1 (assembleRow.length+1) rows
    (fun j=>30*j) (by decide) (by decide) (guard_at ..) (BlockProgress a) body rows 0 a (by omega) pc start dim one init
  exact ⟨t,f,go,code_halted _ _ _ _ _ exit,by omega,pr.front,pr.values,pr.old⟩
end NLARootBatch.Packed
end
