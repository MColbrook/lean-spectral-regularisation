module

public import SpectralRegularisation.Implementation.RootBatchMomentNaturalReadWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCellWordListWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.MomentConstruction
def inverseAddress:Program:=[.indexAdd 185240 190480 181220 1,.halt]
def writeInverseSlot:Program:=[.indexAdd 191003 191000 185241 1,.write 191003 191001 2,
  .literal 191002 1 3,.add 191001 191001 191002 4,.halt]
def scatterInverseSlot:=sequenceProgram inverseAddress (sequenceProgram momentReadNatural writeInverseSlot)
def inverseSlotResult (a:MachineState):MachineState:=
  let addr:=a.indices 191000+a.indices 185241
  {a with pc:=4,indices:=Function.update a.indices 191003 addr,memory:=Function.update a.memory addr (a.registers 191001),registers:=Function.update (Function.update a.registers 191002 1) 191001 (a.registers 191001+1)}
def inverseIndexKept (k:ℕ):Prop:=5≤k ∧ k∉[185240,185241,185242,191003]
def inverseRealKept (k:ℕ):Prop:=4≤k ∧ k≠191001 ∧ k≠191002
instance (k:ℕ):Decidable (inverseIndexKept k):=by unfold inverseIndexKept;infer_instance
instance (k:ℕ):Decidable (inverseRealKept k):=by unfold inverseRealKept;infer_instance

theorem scatter_inverse_slot (a:MachineState) (pc:a.pc=0) (label:ℕ)
    (word:a.memory (a.indices 190480+a.indices 181220)=(label:ℝ)):
    ∃ t f,execute scatterInverseSlot t a=some f ∧ Halted scatterInverseSlot f ∧
      t≤21+11*Nat.clog 2 (label+1) ∧ f.memory=Function.update a.memory (a.indices 191000+label) (a.registers 191001) ∧
      f.registers 191001=a.registers 191001+1 ∧ (∀ k,inverseIndexKept k → f.indices k=a.indices k) ∧
      ∀ k,inverseRealKept k → f.registers k=a.registers k:=by
  let b:={a with pc:=1,indices:=Function.update a.indices 185240 (a.indices 190480+a.indices 181220)}
  have addr:execute inverseAddress 1 a=some b:=by simp [inverseAddress,execute,step,pc,b]
  have hs:Halted inverseAddress b:=rfl
  let c:={b with pc:=0}
  have atWord:c.memory (c.indices 185240)=(label:ℝ):=by simpa [c,b] using word
  obtain ⟨u,g,load,hg,cost,idx,mem,frame,re⟩:=moment_read_natural c rfl label atWord
  let e:={g with pc:=0}
  have copy:execute writeInverseSlot 4 e=some (inverseSlotResult e):=by
    simp [writeInverseSlot,execute,step,inverseSlotResult,show e.pc=0 from rfl,Function.update_apply]
  have halt:Halted writeInverseSlot (inverseSlotResult e):=rfl
  have base:e.indices 191000=a.indices 191000:=(frame _ (by decide) (by decide) (by decide)).trans (by simp [c,b])
  have value:e.registers 191001=a.registers 191001:=re _ (by decide)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ addr hs (execute_sequence _ _ _ _ _ _ _ load hg copy),
    halted_sequence _ _ _ (halted_sequence _ _ _ halt),?_,?_,?_,?_,?_⟩
  · change 1+1+(u+1+4)≤_;omega
  · change Function.update e.memory (e.indices 191000+e.indices 185241) (e.registers 191001)=_
    rw [base,value,show e.indices 185241=label from idx,show e.memory=a.memory from mem]
  · change (inverseSlotResult e).registers 191001=_;simp [inverseSlotResult,value]
  · intro k ⟨lo,out⟩;simp at out
    change (inverseSlotResult e).indices k=_;simp [inverseSlotResult,Function.update_apply,out]
    exact (frame k lo (by tauto) (by tauto)).trans (by simp [c,b,Function.update_apply,out])
  · intro k ⟨lo,p,q⟩
    change (inverseSlotResult e).registers k=_
    simpa [inverseSlotResult,Function.update_apply,p,q] using re k lo
end NLARootBatch.MomentGeometry
end
