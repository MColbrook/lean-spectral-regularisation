module

public import SpectralRegularisation.Implementation.RootBatchNominalLedgerCellWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
namespace NLARootBatch.Log.Nominal
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def packCell:=sequenceProgram (program cellArgs) storeCell
def cellMemory (a:MachineState):=
  Function.update (Function.update (Function.update (Function.update a.memory (leftPtr a) (a.memory (recordPtr a)*a.memory (uPtr a)))
    (leftPtr a+1) (a.memory (recordPtr a+1)*a.memory (uPtr a))) (rightPtr a) (a.memory (vPtr a))) (rightPtr a+1) 0
theorem packed_cell (a:MachineState)(pc:a.pc=0)(one:a.indices 187707=1):
    ∃ f,execute packCell 28 a=some f ∧ Halted packCell f ∧ f.memory=cellMemory a ∧
    (∀ i : ℕ, (i < 187721 ∨ 187728 < i) → f.indices i=a.indices i) ∧
    ∀ i : ℕ, (i < 187721 ∨ 187727 < i) → f.registers i=a.registers i:=by
  let c:={run cellArgs a with pc:=0}
  have cm:c.memory=a.memory:=run_memory _ _
  have cr:c.registers=a.registers:=run_reals _ _
  obtain ⟨ad,done,_⟩:=program_correct cellArgs a pc
  obtain ⟨go,hf⟩:=store_cell c rfl
  obtain ⟨s0,s1,u,v,l0,l1,r0,r1⟩:=cell_addresses a one
  refine ⟨_,execute_sequence (program cellArgs) storeCell a (run cellArgs a) (stored c) 16 11 ad done go,
    halted_sequence _ _ _ hf,?_,?_,?_⟩
  · change storeMem c=cellMemory a
    simp only [storeMem,cellMemory,c,run_memory,s0,s1,u,v,l0,l1,r0,r1]
  · intro i hi
    change (run cellArgs a).indices i=a.indices i
    apply run_index_outside;intro x hx
    have h:i∉cellArgs.map destination:=by simp [cellArgs,destination];omega
    exact fun eq=>h (List.mem_map.mpr ⟨x,hx,eq.symm⟩)
  · intro i hi
    change (stored c).registers i=_
    simpa [stored,Function.update_of_ne (show i≠187721 by omega),Function.update_of_ne (show i≠187722 by omega),
      Function.update_of_ne (show i≠187723 by omega),Function.update_of_ne (show i≠187724 by omega),Function.update_of_ne (show i≠187725 by omega),
      Function.update_of_ne (show i≠187726 by omega),Function.update_of_ne (show i≠187727 by omega)] using congrFun cr i
theorem cell_word_values (a:MachineState)(sep:leftPtr a+2≤rightPtr a):
    NLAPolynomialDegree.readComplex (cellMemory a) (leftPtr a) 0=
      (⟨a.memory (recordPtr a),a.memory (recordPtr a+1)⟩:ℂ)*(a.memory (uPtr a):ℂ) ∧
    NLAPolynomialDegree.readComplex (cellMemory a) (rightPtr a) 0=(a.memory (vPtr a):ℂ) ∧
    ∀ x,(x<leftPtr a ∨ leftPtr a+2≤x) → (x<rightPtr a ∨ rightPtr a+2≤x) → cellMemory a x=a.memory x:=by
  refine ⟨?_,?_,?_⟩
  · apply Complex.ext <;> simp [NLAPolynomialDegree.readComplex,cellMemory,
      Function.update_of_ne (show leftPtr a≠rightPtr a+1 by omega),Function.update_of_ne (show leftPtr a+1≠rightPtr a+1 by omega),
      Function.update_of_ne (show leftPtr a≠rightPtr a by omega),Function.update_of_ne (show leftPtr a+1≠rightPtr a by omega)]
  · apply Complex.ext <;> simp [NLAPolynomialDegree.readComplex,cellMemory]
  · intro x hx hy
    simp [cellMemory,Function.update_of_ne (show x≠leftPtr a by omega),Function.update_of_ne (show x≠leftPtr a+1 by omega),
      Function.update_of_ne (show x≠rightPtr a by omega),Function.update_of_ne (show x≠rightPtr a+1 by omega)]
end NLARootBatch.Log.Nominal
end
