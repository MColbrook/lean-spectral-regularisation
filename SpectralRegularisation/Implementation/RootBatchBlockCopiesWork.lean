module

public import SpectralRegularisation.Implementation.RootBatchDispatchWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Charged copies between disjoint physical blocks. All sizes and
addresses are read from the caller's high natural registers. This kernel
is shared by collection of selected vector rows and the pending-update log. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Copy
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

structure Ports where
  len : ℕ
  src : ℕ
  dst : ℕ
  lenHigh : 130800≤len
  srcHigh : 130800≤src
  dstHigh : 130800≤dst

def args (p : Ports) : List Assignment :=
  [.literal 130799 0,.add 0 p.len 130799,.add 15 p.src 130799,.add 16 p.dst 130799]

def block (p : Ports) := sequenceProgram (program (args p)) copyWordsProgram

def disjoint (a : MachineState) (p : Ports) : Prop :=
  a.indices p.dst+a.indices p.len≤a.indices p.src ∨ a.indices p.src+a.indices p.len≤a.indices p.dst

def placed (a : MachineState) (p : Ports) (mem : ℕ→ℝ) : ℕ→ℝ :=
  memoryBlockWrite mem (a.indices p.dst) (a.indices p.len) (fun j=>mem (a.indices p.src+j))

def images (a : MachineState) : List Ports→(ℕ→ℝ)→(ℕ→ℝ)
  | [],mem=>mem
  | p::ps,mem=>images a ps (placed a p mem)

def code : List Ports→Program
  | []=>[.halt]
  | p::ps=>sequenceProgram (block p) (code ps)

def clock (a : MachineState) : List Ports→ℕ
  | []=>0
  | p::ps=>6*a.indices p.len+12+clock a ps

theorem setup_frame (p : Ports) (s : MachineState) (i : ℕ) (h : 130800 ≤ i) :
    (run (args p) s).indices i=s.indices i := by
  apply run_index_outside
  intro x hx
  simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

theorem block_exec (p : Ports) (a s : MachineState) (pc : s.pc=0)
    (high : ∀ i,130800 ≤ i→s.indices i=a.indices i) (sep : disjoint a p) :
    ∃ t f,execute (block p) t s=some f ∧ Halted (block p) f ∧ t≤6*a.indices p.len+11 ∧
      (∀ i,130800 ≤ i→f.indices i=a.indices i) ∧ f.memory=placed a p s.memory := by
  let u:=run (args p) s
  have hlen:=p.lenHigh
  have hsrc:=p.srcHigh
  have hdst:=p.dstHigh
  have idx (i : ℕ) (hi : 130800 ≤ i) : i≠130799 ∧ i≠0 ∧ i≠15 ∧ i≠16:=by omega
  have lo : u.indices 0=a.indices p.len ∧ u.indices 15=a.indices p.src ∧ u.indices 16=a.indices p.dst:=by
    simp [u,args,run,applyAssignment,value,destination,(idx _ hlen).1,(idx _ hsrc).1,
      (idx _ hsrc).2.1,(idx _ hdst).1,(idx _ hdst).2.1,(idx _ hdst).2.2.1,
      high _ hlen,high _ hsrc,high _ hdst]
  have mem : u.memory=s.memory:=run_memory _ _
  obtain ⟨ei,hi,_⟩:=NLANaturalIndexCode.program_correct (args p) s pc
  obtain ⟨v,b,eb,hb,words,frame,_,idxF,ct⟩:=copyWordsProgram_correct _ _ _ {u with pc:=0} rfl
    lo.1 lo.2.1 lo.2.2 sep
  have ex:=execute_sequence (program (args p)) copyWordsProgram s u b 4 v ei hi eb
  refine ⟨4+1+v,_,ex,halted_sequence _ _ _ hb,by omega,?_,?_⟩
  · intro i h
    exact (idxF i (by omega)).trans ((setup_frame p s i h).trans (high _ h))
  · funext x
    change b.memory x=_
    by_cases inside : a.indices p.dst≤x ∧ x<a.indices p.dst+a.indices p.len
    · let j:=x-a.indices p.dst
      have je : a.indices p.dst+j=x:=by dsimp [j];omega
      have jl : j<a.indices p.len:=by dsimp [j];omega
      rw [←je,placed,memoryBlockWrite_inside _ _ _ _ j jl]
      exact (words j jl).trans (congrFun mem _)
    · have out : x<a.indices p.dst ∨ a.indices p.dst+a.indices p.len≤x:=by omega
      rw [placed,memoryBlockWrite_outside _ _ _ _ x out]
      exact (frame x out).trans (congrFun mem _)

theorem copies_exec (ps : List Ports) (a s : MachineState) (pc : s.pc=0)
    (high : ∀ i,130800 ≤ i→s.indices i=a.indices i)
    (sep : ∀ p∈ps,disjoint a p) :
    ∃ t f,execute (code ps) t s=some f ∧ Halted (code ps) f ∧ t≤clock a ps ∧
      (∀ i,130800 ≤ i→f.indices i=a.indices i) ∧ f.memory=images a ps s.memory := by
  induction ps generalizing s with
  | nil =>
    exact ⟨0,s,rfl,by simp [Halted,pc,code],le_rfl,high,rfl⟩
  | cons p ps ih =>
    obtain ⟨t,b,eb,hb,tb,save,mem⟩:=block_exec p a s pc high (sep p (by simp))
    obtain ⟨u,c,ec,hc,uc,ix,mc⟩:=ih {b with pc:=0} rfl save (fun q h=>sep q (by simp [h]))
    have ex:=execute_sequence (block p) (code ps) s b c t u eb hb ec
    refine ⟨_,_,ex,halted_sequence _ _ _ hc,?_,ix,?_⟩
    · change t+1+u≤6*a.indices p.len+12+clock a ps;omega
    · change c.memory=images a ps (placed a p s.memory)
      change c.memory=images a ps b.memory at mc
      rwa [mem] at mc

end NLARootBatch.Copy
end
