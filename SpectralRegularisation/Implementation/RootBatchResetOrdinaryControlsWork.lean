module

public import SpectralRegularisation.Implementation.RootBatchFrozenScoresAcrossPublicationWork
public import SpectralRegularisation.Implementation.RootIndividualRoundControlsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Correction
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
def ordinaryControls:Program:=[.copy 114000 106180 1,.add 114001 114001 114001 2,.add 114001 114001 114001 3,
  .add 114001 114001 114001 4,.indexLiteral 187749 0 5,.indexAdd 114004 107700 187749 6,.halt]
def restoreControls (s:MachineState):MachineState:=
  {s with
    pc:=6
    registers:=Function.update (Function.update s.registers 114000 (s.registers 106180)) 114001
      (((s.registers 114001+s.registers 114001)+(s.registers 114001+s.registers 114001))+
       ((s.registers 114001+s.registers 114001)+(s.registers 114001+s.registers 114001)))
    indices:=Function.update (Function.update s.indices 187749 0) 114004 (s.indices 107700)}
theorem restore_ordinary_controls {p:Parameters}(s:MachineState)(pc:s.pc=0)(acc:accelerated p)
    (level:s.indices 91010=p.L)(rad:s.registers 106180=p.radius)(delta:s.registers 90000=p.delta)
    (threshold:s.registers 114001=4*M p)(cap:s.indices 107700=paperM p.n p.depth):
    execute ordinaryControls 6 s=some (restoreControls s) ∧ Halted ordinaryControls (restoreControls s) ∧ RoundControls p (restoreControls s) ∧
      (restoreControls s).memory=s.memory ∧ (restoreControls s).indices 31=s.indices 31 ∧
      (∀ i,i≠114004 → i≠187749 → (restoreControls s).indices i=s.indices i) ∧
      (∀ i,i≠114000 → i≠114001 → (restoreControls s).registers i=s.registers i):=by
  have large:¬p.n<1048576:=by have:=acc.2;norm_num at *;omega
  refine ⟨?_,?_,?_,rfl,rfl,?_,?_⟩
  · simp [ordinaryControls,restoreControls,execute,step,pc,Function.update_apply,Function.update_idem]
  · simp [ordinaryControls,restoreControls,Halted]
  · constructor
    · exact level
    · exact rad
    · exact delta
    · exact rad
    · simp [restoreControls,large,threshold,Q];ring
    · simpa [restoreControls,large] using cap
  · intro i a b;simp [restoreControls,Function.update_apply,a,b]
  · intro i a b;simp [restoreControls,Function.update_apply,a,b]
end NLARootBatch.Log.Correction
end
