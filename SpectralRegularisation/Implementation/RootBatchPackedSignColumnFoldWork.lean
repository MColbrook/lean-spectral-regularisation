module

public import SpectralRegularisation.Implementation.RootBatchGatherSignsWork

@[expose] public section

/-! The shared one-pass column accumulation in a grouped sign query.
The input sign word is scaled back before the uniform integer bias is
added. The memory and the address and scale inputs remain available. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

def gather : Program := [
  .literal 131004 0 1,.literal 131005 0 2,.indexLiteral 131003 0 3,
  .indexLiteral 131004 1 4,.indexBranchLT 131003 131000 5 15,
  .indexAdd 131005 131001 131003 6,.indexAdd 131006 131002 131003 7,
  .read 131006 131005 8,.read 131007 131006 9,.mul 131007 131009 131007 10,
  .add 131008 131007 131010 11,.mul 131008 131006 131008 12,
  .add 131004 131004 131008 13,.add 131005 131005 131007 14,
  .indexAdd 131003 131003 131004 4,.halt]

def column (s : MachineState) (j : ℕ) := s.memory (s.indices 131001+j)
def sign (s : MachineState) (j : ℕ) := s.registers 131009*s.memory (s.indices 131002+j)
def term (s : MachineState) (j : ℕ) := column s j*(sign s j+s.registers 131010)

def boot (s : MachineState) : MachineState :=
  {s with
   pc := 4
   registers:=Function.update (Function.update s.registers 131004 0) 131005 0
   indices:=Function.update (Function.update s.indices 131003 0) 131004 1}

def next (s : MachineState) : MachineState :=
  let j:=s.indices 131003
  let c:=column s j
  let v:=sign s j
  let prod:=term s j
  {s with
   pc := 4
   indices:=Function.update (Function.update (Function.update s.indices 131005 (s.indices 131001+j)) 131006
     (s.indices 131002+j)) 131003 (j+s.indices 131004)
   registers:=Function.update (Function.update (Function.update (Function.update (Function.update s.registers
     131006 c) 131007 v) 131008 prod) 131004 (s.registers 131004+prod)) 131005 (s.registers 131005+v)}

structure Accumulator (a s : MachineState) (j : ℕ) : Prop where
  pc : s.pc=4
  index : s.indices 131003=j
  one : s.indices 131004=1
  sum : s.registers 131004=∑ i∈Finset.range j,term a i
  digits : s.registers 131005=∑ i∈Finset.range j,sign a i
  memory : s.memory=a.memory
  indices : ∀ i, (i < 131003 ∨ 131007 ≤ i) →  s.indices i=a.indices i
  registers : ∀ i, (i < 131004 ∨ 131009 ≤ i) →  s.registers i=a.registers i

theorem gather_start (s : MachineState) (pc : s.pc=0) :
    execute gather 4 s=some (boot s) ∧ Accumulator s (boot s) 0 := by
  constructor
  · simp [execute,step,gather,pc,boot]
  · refine ⟨rfl,?_,?_,?_,?_,rfl,?_,?_⟩
    all_goals try (solve | simp [boot])
    · intro i hi; simp [boot,show i≠131003 by omega,show i≠131004 by omega]
    · intro i hi; simp [boot,show i≠131004 by omega,show i≠131005 by omega]

theorem gather_body (s : MachineState) (pc : s.pc=5) : execute gather 10 s=some (next s) := by
  simp [execute,step,gather,pc,next,column,sign,term,Function.update_idem]

theorem gather_next {a s : MachineState} {j : ℕ} (h : Accumulator a s j) : Accumulator a (next s) (j+1) := by
  have hc : column s j=column a j := by simp [column,h.memory,h.indices 131001 (by decide)]
  have hs : sign s j=sign a j := by simp [sign,h.memory,h.indices 131002 (by decide),h.registers 131009 (by decide)]
  have ht : term s j=term a j := by simp [term,hc,hs,h.registers 131010 (by decide)]
  refine ⟨rfl,?_,?_,?_,?_,h.memory,?_,?_⟩
  · simp [next,h.index,h.one]
  · simp [next,h.one]
  · simp [next,h.index,h.sum,ht,Finset.sum_range_succ]
  · simp [next,h.index,h.digits,hs,Finset.sum_range_succ]
  · intro i hi
    simp [next,show i≠131003 by omega,show i≠131005 by omega,show i≠131006 by omega,h.indices i hi]
  · intro i hi
    simp [next,show i≠131004 by omega,show i≠131005 by omega,show i≠131006 by omega,
      show i≠131007 by omega,show i≠131008 by omega,h.registers i hi]

theorem gather_loop (a : MachineState) (rem j : ℕ) (s : MachineState) (h : Accumulator a s j)
    (total : j+rem=a.indices 131000) :
    ∃ f,execute gather (11*rem+1) s=some f ∧ Halted gather f ∧ Accumulator a {f with pc:=4} (a.indices 131000) := by
  induction rem generalizing s j with
  | zero =>
    have eq : j=a.indices 131000:=by omega
    refine ⟨{s with pc:=15},?_,rfl,?_⟩
    · simp [execute,step,gather,h.pc,h.index,h.indices 131000 (by decide),eq]
    · rw [←eq];exact {h with pc:=rfl}
  | succ rem ih =>
    have g : j<a.indices 131000:=by omega
    have enter : execute gather 1 s=some {s with pc:=5} := by
      simp [execute,step,gather,h.pc,h.index,h.indices 131000 (by decide),g]
    have body:=gather_body {s with pc:=5} rfl
    have same : next {s with pc:=5}=next s := rfl
    rw [same] at body
    have both:=NLAScalarTrialSelector.execute_trans gather 1 10 _ _ _ enter body
    obtain ⟨f,ex,halt,acc⟩:=ih (j+1) (next s) (gather_next h) (by omega)
    refine ⟨f,?_,halt,acc⟩
    have all:=NLAScalarTrialSelector.execute_trans gather (1+10) (11*rem+1) _ _ _ both ex
    simpa only [show 1+10+(11*rem+1)=11*(rem+1)+1 by omega] using all

theorem gather_correct (s : MachineState) (pc : s.pc=0) :
    ∃ f,execute gather (11*s.indices 131000+5) s=some f ∧ Halted gather f ∧
      f.registers 131004=(∑ i∈Finset.range (s.indices 131000),term s i) ∧
      f.registers 131005=(∑ i∈Finset.range (s.indices 131000),sign s i) ∧
      s.memory=f.memory ∧ (∀ i, (i < 131003 ∨ 131007 ≤ i) →  f.indices i=s.indices i) ∧
      (∀ i, (i < 131004 ∨ 131009 ≤ i) →  f.registers i=s.registers i) := by
  obtain ⟨booted,start⟩:=gather_start s pc
  obtain ⟨f,ex,halt,acc⟩:=gather_loop s (s.indices 131000) 0 (boot s) start (by omega)
  refine ⟨f,?_,halt,acc.sum,acc.digits,acc.memory.symm,acc.indices,acc.registers⟩
  have all:=NLAScalarTrialSelector.execute_trans gather 4 (11*s.indices 131000+1) _ _ _ booted ex
  simpa only [show 4+(11*s.indices 131000+1)=11*s.indices 131000+5 by omega] using all

end NLARootBatch.Packed
end
