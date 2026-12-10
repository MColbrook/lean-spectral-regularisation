module

public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Preservation
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def savedPorts : List ℕ := [118000,120001,181210,181211,181212,181213]
def safeInstruction (v:Instruction):Bool:=match v.indexDestination with | none=>true | some k=> !(savedPorts.contains k)
def Safe (p:Program):Prop:=p.all safeInstruction=true

theorem safe_sequence {p q:Program} (hp:Safe p) (hq:Safe q):Safe (sequenceProgram p q):=by
  simp only [Safe,List.all_eq_true] at *
  intro instr member
  simp only [sequenceProgram,embedProgram,List.append_nil,List.mem_append,firstPrefix,List.mem_map] at member
  rcases member with ⟨v,h,rfl⟩|⟨v,h,rfl⟩
  · have trueV:=hp v h;cases v <;> simpa [safeInstruction,relocateInstruction,Instruction.indexDestination] using trueV
  · have trueV:=hq v h;cases v <;> simpa [safeInstruction,relocateInstruction,Instruction.indexDestination] using trueV

theorem safe_execution {p:Program} (hp:Safe p) {a f:MachineState} {t:ℕ} (ex:execute p t a=some f)
    {k:ℕ} (mem:k∈savedPorts):f.indices k=a.indices k:=by
  apply execute_keeps_index _ _ _ _ _ _ ex
  simp only [Safe,List.all_eq_true] at hp
  simp only [programKeepsIndex,List.all_eq_true,decide_eq_true_eq]
  intro i hi h
  have test:=hp i hi
  simp [safeInstruction,h,mem] at test
end NLARootBatch.Preservation
end
