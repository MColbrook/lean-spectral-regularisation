module

public import SpectralRegularisation.Implementation.ComplexArrayCopyWork
public import SpectralRegularisation.Implementation.RootTerminalLoopCheckpointWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalCompact
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

structure CopySlots where
  count : ℕ
  source : ℕ
  target : ℕ

def CopySlots.safe (s : CopySlots) := 32≤s.count ∧ 32≤s.source ∧ 32≤s.target

def args (p : CopySlots) : List Assignment := [.literal 6 0,.add 0 p.count 6,.add 15 p.source 6,.add 16 p.target 6]

def piece (p : CopySlots) := sequenceProgram (program (args p)) copyWordsProgram

def copyMemory (m : ℕ→ℝ) (count source target : ℕ) (j : ℕ) :=
  if target≤j ∧ j<target+count then m (source+(j-target)) else m j

theorem piece_correct (p : CopySlots) (s : MachineState) (safe : p.safe)
    (sep : s.indices p.target+s.indices p.count≤s.indices p.source ∨ s.indices p.source+s.indices p.count≤s.indices p.target) :
    ∃ (t : ℕ) (f : MachineState),execute (piece p) t {s with pc:=0}=some f ∧ Halted (piece p) f ∧
      t≤6*s.indices p.count+11 ∧ f.memory=copyMemory s.memory (s.indices p.count) (s.indices p.source) (s.indices p.target) ∧
      (∀ j,32≤j → f.indices j=s.indices j) ∧ (∀ j,9≤j → f.registers j=s.registers j) := by
  let a:=run (args p) {s with pc:=0}
  obtain ⟨c,x,y⟩:=safe
  have ne (i j : ℕ) (hi : 32 ≤ i) (hj : j < 32) : i ≠ j := by omega
  have ports : a.indices 0=s.indices p.count ∧ a.indices 15=s.indices p.source ∧ a.indices 16=s.indices p.target:=by
    simp (disch := decide) [a,args,run,applyAssignment,destination,value,Function.update_apply,
      ne p.count _ c,ne p.source _ x,ne p.target _ y]
  obtain ⟨cnt,src,dst⟩:=ports
  obtain ⟨u,b,ex,hb,words,frame,_,high,cost⟩:=copyWordsProgram_correct _ _ _ {a with pc:=0} rfl cnt src dst sep
  have prep:=program_correct (args p) {s with pc:=0} rfl
  have all:=execute_sequence _ _ _ _ _ _ _ prep.1 prep.2.1 ex
  have am : a.memory=s.memory:=run_memory _ _
  have ar : a.registers=s.registers:=run_reals _ _
  have re:=NLARealRegisterFrames.execute_keeps_large_reals copyWordsProgram 9 u _ b NLAComplexArrayCopy.copyWords_real_writes ex
  refine ⟨_,_,all,halted_sequence _ _ _ hb,?_,?_,?_,?_⟩
  · change 4+1+u≤_
    omega
  · change b.memory=_
    funext j
    by_cases inSeg : s.indices p.target≤j ∧ j<s.indices p.target+s.indices p.count
    · rw [copyMemory,if_pos inSeg]
      have h:=words (j-s.indices p.target) (by omega)
      have e : s.indices p.target+(j-s.indices p.target)=j:=by omega
      rw [e] at h
      exact h.trans (congrFun am _)
    · rw [copyMemory,if_neg inSeg]
      exact (frame j (by omega)).trans (congrFun am j)
  · intro j hj
    change b.indices j=s.indices j
    refine (high j (by omega)).trans ?_
    apply run_index_outside (args p) {s with pc:=0} j
    simp [args,destination]
    omega
  · intro j hj
    exact (re j hj).trans (congrFun ar j)

#print axioms piece_correct
end NLARootTerminalCompact
end

