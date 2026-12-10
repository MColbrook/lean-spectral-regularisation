module

public import SpectralRegularisation.Implementation.RootBatchPackedSignInitialBiasWork

@[expose] public section

/-! A charged scalar kernel computes the ordinary real dot product of
two contiguous sign vectors, preserving memory and all other callers'
registers. It also handles zero length. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation

def dotCode : Program := [
  .indexLiteral 131104 0 1,.indexLiteral 131105 1 2,.literal 131101 0 3,
  .indexBranchLT 131104 131100 4 11,
  .indexAdd 131106 131102 131104 5,.indexAdd 131107 131103 131104 6,
  .read 131102 131106 7,.read 131103 131107 8,.mul 131102 131102 131103 9,
  .add 131101 131101 131102 10,.indexAdd 131104 131104 131105 3,.halt]

def dots (a : MachineState) (j : ℕ) := ∑ i∈Finset.range j,a.memory (a.indices 131102+i)*a.memory (a.indices 131103+i)
def init (a : MachineState) : MachineState :=
  {a with
    pc := 3
    indices := Function.update (Function.update a.indices 131104 0) 131105 1
    registers := Function.update a.registers 131101 0}
def next (s : MachineState) : MachineState :=
  let x:=s.indices 131102+s.indices 131104
  let y:=s.indices 131103+s.indices 131104
  let p:=s.memory x*s.memory y
  {s with
    pc := 3
    indices := Function.update (Function.update (Function.update s.indices 131106 x) 131107 y)
      131104 (s.indices 131104+s.indices 131105)
    registers := Function.update (Function.update (Function.update (Function.update s.registers 131102 (s.memory x))
      131103 (s.memory y)) 131102 p) 131101 (s.registers 131101+p)}

structure DotInv (a s : MachineState) (j : ℕ) : Prop where
  pc : s.pc=3
  pos : s.indices 131104=j
  one : s.indices 131105=1
  val : s.registers 131101=dots a j
  ix : ∀ i,(i<131104 ∨ 131108 ≤ i)→s.indices i=a.indices i
  rg : ∀ i,(i<131101 ∨ 131104 ≤ i)→s.registers i=a.registers i
  mem : s.memory=a.memory

theorem dot_init {a : MachineState} (pc : a.pc=0) :
    execute dotCode 3 a=some (init a) ∧ DotInv a (init a) 0 := by
  constructor
  · simp [execute,step,dotCode,pc,init]
  · refine ⟨rfl,?_,?_,?_,?_,?_,rfl⟩
    · simp [init]
    · simp [init]
    · simp [init,dots]
    · intro i hi;simp [init,show i≠131104 by omega,show i≠131105 by omega]
    · intro i hi;simp [init,show i≠131101 by omega]

theorem dot_step {a s : MachineState} {j : ℕ} (h : DotInv a s j) (hj : j<a.indices 131100) :
    execute dotCode 8 s=some (next s) ∧ DotInv a (next s) (j+1) := by
  have g : s.indices 131104<s.indices 131100:=by rw [h.pos,h.ix 131100 (by decide)];exact hj
  constructor
  · simp [execute,step,dotCode,h.pc,g,next]
  · refine ⟨rfl,?_,?_,?_,?_,?_,h.mem⟩
    · simp [next,h.pos,h.one]
    · simp [next,h.one]
    · simp [next,h.val,dots,Finset.sum_range_succ,h.pos,h.mem,h.ix 131102 (by decide),h.ix 131103 (by decide)]
    · intro i hi;simp [next,show i≠131104 by omega,show i≠131106 by omega,show i≠131107 by omega,h.ix i hi]
    · intro i hi;simp [next,show i≠131101 by omega,show i≠131102 by omega,show i≠131103 by omega,h.rg i hi]

theorem dot_loop {a : MachineState} (left j : ℕ) (s : MachineState) (h : DotInv a s j)
    (len : j+left=a.indices 131100) :
    ∃ f,execute dotCode (8*left+1) s=some f ∧ Halted dotCode f ∧ DotInv a {f with pc:=3} (a.indices 131100) := by
  induction left generalizing j s with
  | zero =>
    have eq : j=a.indices 131100:=by omega
    refine ⟨{s with pc:=11},?_,rfl,?_⟩
    · simp [execute,step,dotCode,h.pc,h.pos,h.ix 131100 (by decide),eq]
    · rw [←eq];exact {h with pc:=rfl}
  | succ rem ih =>
    obtain ⟨e,good⟩:=dot_step h (by omega)
    obtain ⟨f,ex,halt,res⟩:=ih (j+1) (next s) good (by omega)
    refine ⟨f,?_,halt,res⟩
    simpa only [show 8+(8*rem+1)=8*(rem+1)+1 by omega] using
      NLAScalarTrialSelector.execute_trans dotCode 8 (8*rem+1) _ _ _ e ex

theorem real_dot (s : MachineState) (pc : s.pc=0) :
    ∃ f,execute dotCode (8*s.indices 131100+4) s=some f ∧ Halted dotCode f ∧
      f.registers 131101=dots s (s.indices 131100) ∧ f.memory=s.memory ∧
      (∀ i,(i<131104 ∨ 131108 ≤ i)→f.indices i=s.indices i) ∧
      (∀ i,(i<131101 ∨ 131104 ≤ i)→f.registers i=s.registers i) := by
  obtain ⟨e,h⟩:=dot_init pc
  obtain ⟨f,ex,halt,res⟩:=dot_loop (s.indices 131100) 0 (init s) h (by omega)
  refine ⟨f,?_,halt,res.val,res.mem,res.ix,res.rg⟩
  simpa only [show 3+(8*s.indices 131100+1)=8*s.indices 131100+4 by omega] using
    NLAScalarTrialSelector.execute_trans dotCode 3 (8*s.indices 131100+1) _ _ _ e ex

end NLARootBatch.Proxy
end
