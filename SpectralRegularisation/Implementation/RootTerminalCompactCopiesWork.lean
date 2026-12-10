module

public import SpectralRegularisation.Implementation.RootTerminalCompactCopyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalCompact
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def copies : List CopySlots→Program
  | []=>[.halt]
  | p::ps=>sequenceProgram (piece p) (copies ps)

def copyList (idx : ℕ→ℕ) (mem : ℕ→ℝ) : List CopySlots→(ℕ→ℝ)
  | []=>mem
  | p::ps=>copyList idx (copyMemory mem (idx p.count) (idx p.source) (idx p.target)) ps

def copyClock (idx : ℕ→ℕ) : List CopySlots→ℕ
  | []=>0
  | p::ps=>6*idx p.count+12+copyClock idx ps

theorem copies_correct (ps : List CopySlots) (s : MachineState) (idx : ℕ→ℕ)
    (same : ∀ i,32 ≤ i → s.indices i=idx i)
    (conditions : ∀ p∈ps,p.safe ∧ (idx p.target+idx p.count ≤ idx p.source ∨ idx p.source+idx p.count ≤ idx p.target)) :
    ∃ (t : ℕ) (f : MachineState),execute (copies ps) t {s with pc:=0}=some f ∧ Halted (copies ps) f ∧
      t≤copyClock idx ps ∧ f.memory=copyList idx s.memory ps ∧
      (∀ j,32≤j → f.indices j=s.indices j) ∧ (∀ j,9≤j → f.registers j=s.registers j) := by
  induction ps generalizing s with
  | nil => exact ⟨0,_,rfl,rfl,le_rfl,rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  | cons p tail ih =>
    obtain ⟨safe,disjoint⟩:=conditions p (List.mem_cons_self ..)
    obtain ⟨hn,hs,hd⟩:=safe
    obtain ⟨u,b,eb,hb,cu,m,i,r⟩:=piece_correct p s ⟨hn,hs,hd⟩
      (by simpa only [same _ hn,same _ hs,same _ hd] using disjoint)
    have next (z : ℕ) (hz : 32≤z) : b.indices z=idx z :=(i z hz).trans (same z hz)
    obtain ⟨v,f,ef,hf,cv,m',i',r'⟩:=ih b next (fun p hp=>conditions p (List.mem_cons_of_mem _ hp))
    have full:=execute_sequence _ _ _ _ _ _ _ eb hb ef
    rw [same _ hn,same _ hs,same _ hd] at m
    rw [same _ hn] at cu
    refine ⟨_,_,full,halted_sequence _ _ _ hf,?_,?_,fun z hz=>(i' z hz).trans (i z hz),fun z hz=>(r' z hz).trans (r z hz)⟩
    · simp only [copyClock];omega
    · change f.memory=_
      simpa only [copyList,m] using m'
#print axioms copies_correct
end NLARootTerminalCompact
end

