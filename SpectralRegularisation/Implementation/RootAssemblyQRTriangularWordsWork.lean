module

public import SpectralRegularisation.Implementation.RootAssemblyQRTriangularWordsSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def publishTriangularColumn:Program:=sequenceProgram triRoute (sequenceProgram NLARealWordAdd.addProgram triTail)

/-- At the real packed-pass coefficient addresses, add the two computed
vectors and append the same d as a complex-compatible triangular diagonal. -/
theorem triangular_column_words (s:MachineState) (j:ℕ) (pc:s.pc=0) (rank:s.indices 178101=j)
    (left:s.indices 178153+2*j≤s.indices 31) (right:s.indices 178151+2*j≤s.indices 31):
    ∃ (t:ℕ) (f:MachineState),execute publishTriangularColumn t s=some f ∧ Halted publishTriangularColumn f ∧
      t≤18*j+22 ∧ f.indices 109=s.indices 31 ∧ f.indices 110=s.indices 31+2*j ∧ f.indices 31=s.indices 31+2*j+2 ∧
      (∀ i:ℕ,i<2*j → f.memory (s.indices 31+i)=s.memory (s.indices 178153+i)+s.memory (s.indices 178151+i)) ∧
      f.memory (s.indices 31+2*j)=s.registers 14 ∧ f.memory (s.indices 31+2*j+1)=0 ∧
      (∀ a:ℕ,a<s.indices 31 ∨ f.indices 31≤a → f.memory a=s.memory a) ∧
      (∀ (i : ℕ), 95 ≤ i → i≠109 → i≠110 → f.indices i=s.indices i) ∧
      (∀ (i : ℕ), 12 ≤ i → f.registers i=s.registers i):=by
  obtain ⟨setup,st⟩:=tri_route s pc
  obtain ⟨n,lb,rb,ob,base,diag,keep⟩:=tri_arguments s
  rw [rank] at n diag
  let a:={triReady s with pc:=0}
  obtain ⟨v,g,add,ha,_,clock,words,frame,_,idx,regs⟩:=NLARealWordAdd.addProgram_correct
    (2*j) (s.indices 178153) (s.indices 178151) (s.indices 31) a rfl n lb rb ob (Or.inr left) (Or.inr right)
  have amem:a.memory=s.memory:=rfl
  have aregs:a.registers=s.registers:=rfl
  rw [amem] at words frame
  rw [aregs] at regs
  let b:={g with pc:=0}
  obtain ⟨finish,hf⟩:=tri_tail b rfl
  have gDiag:g.indices 110=s.indices 31+2*j:=(idx 110 (by decide)).trans diag
  have gBase:g.indices 109=s.indices 31:=(idx 109 (by decide)).trans base
  have d:g.registers 14=s.registers 14:=regs 14 (by decide)
  have tail:=execute_sequence NLARealWordAdd.addProgram triTail a g (triDone b) v 6 add ha finish
  have hs:=halted_sequence NLARealWordAdd.addProgram triTail (triDone b) hf
  have all:=execute_sequence triRoute (sequenceProgram NLARealWordAdd.addProgram triTail) s (triReady s) _ 7 (v+1+6) setup st tail
  have frontier:(triDone b).indices 31=s.indices 31+2*j+2:=by simp [triDone,b,gDiag]
  refine ⟨_,_,all,halted_sequence _ _ _ hs,by omega,(show (triDone b).indices 109=s.indices 31 by simpa [triDone,b] using gBase),(show (triDone b).indices 110=s.indices 31+2*j by simpa [triDone,b] using gDiag),
    frontier,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    change (triDone b).memory (s.indices 31+i)=_
    simpa [triDone,b,gDiag,Function.update_of_ne (by omega:s.indices 31+i≠s.indices 31+2*j+1),
      Function.update_of_ne (by omega:s.indices 31+i≠s.indices 31+2*j)] using words i hi
  · change (triDone b).memory _=_
    simp [triDone,b,gDiag,d]
  · change (triDone b).memory _=_
    simp [triDone,b,gDiag]
  · intro x hx
    change x<s.indices 31 ∨ (triDone b).indices 31≤x at hx
    rw [frontier] at hx
    change (triDone b).memory x=_
    simpa [triDone,b,gDiag,Function.update_of_ne (by omega:x≠s.indices 31+2*j+1),
      Function.update_of_ne (by omega:x≠s.indices 31+2*j)] using frame x (by omega)
  · intro i hi n₁ n₂
    change (triDone b).indices i=_
    simpa [triDone,b,Function.update_of_ne (by omega:i≠31),Function.update_of_ne (by omega:i≠92),
      Function.update_of_ne (by omega:i≠93)] using (idx i (by omega)).trans (keep i hi n₁ n₂)
  · intro i hi
    change (triDone b).registers i=_
    simpa [triDone,b,Function.update_of_ne (by omega:i≠11)] using regs i (by omega)
end NLARootMixedQR
end
