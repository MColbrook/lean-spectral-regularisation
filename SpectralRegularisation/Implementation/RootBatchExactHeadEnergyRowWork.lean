module

public import SpectralRegularisation.Implementation.RootAssemblyQRResidualAccumulatorWork
public import SpectralRegularisation.Implementation.RootAssemblyQRResidualWordNormWork
public import SpectralRegularisation.Implementation.RootBatchPairTargetAddressWork
public import SpectralRegularisation.Implementation.RootBatchPairAllQueriesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.ExactHead
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootMixedQR NLABalancedRecoveryStageSequence

def energyArgs : List Assignment := [
 .literal 3 0,.literal 4 2,.add 106 187401 3,.mul 5 187404 187401,.mul 5 5 4,.add 105 187402 5,.add 187406 187403 187404]
def putEnergy : Program := [.write 187406 10 1,.halt]
def energyRow := sequenceProgram (program energyArgs) (sequenceProgram packedEnergyProgram putEnergy)
theorem energy_addresses (a:MachineState) (pc:a.pc=0) : ∃ b,
    execute (program energyArgs) 7 a=some b ∧ Halted (program energyArgs) b ∧ b.memory=a.memory ∧
    b.indices 106=a.indices 187401 ∧ b.indices 105=a.indices 187402+2*(a.indices 187404*a.indices 187401) ∧
    b.indices 187406=a.indices 187403+a.indices 187404 ∧ ∀ k,106<k → k≠187406 → b.indices k=a.indices k:=by
  let b:=run energyArgs a
  obtain ⟨go,stop,_⟩:=program_correct energyArgs a pc
  refine ⟨b,go,stop,run_memory _ _,?_,?_,?_,?_⟩
  · simp [b,energyArgs,run,applyAssignment,destination,NLANaturalIndexCode.value]
  · simp [b,energyArgs,run,applyAssignment,destination,NLANaturalIndexCode.value];ring
  · simp [b,energyArgs,run,applyAssignment,destination,NLANaturalIndexCode.value]
  · intro k hi ne
    simp [b,energyArgs,run,applyAssignment,destination,NLANaturalIndexCode.value,Function.update_of_ne ne,
      Function.update_of_ne (show k≠3 by omega),Function.update_of_ne (show k≠4 by omega),Function.update_of_ne (show k≠5 by omega),
      Function.update_of_ne (show k≠105 by omega),Function.update_of_ne (show k≠106 by omega)]
theorem measure_head_row (a:MachineState) (pc:a.pc=0) : ∃ f,
    execute energyRow (10*a.indices 187401+17) a=some f ∧ Halted energyRow f ∧
    f.memory=Function.update a.memory (a.indices 187403+a.indices 187404)
      (wordEnergy a.memory (a.indices 187402+2*(a.indices 187404*a.indices 187401)) (2*a.indices 187401)) ∧
    ∀ k,106<k → k≠187406 → f.indices k=a.indices k:=by
  obtain ⟨b,go,hb,mem,d,ptr,dest,idx⟩:=energy_addresses a pc
  let c:={b with pc:=0}
  obtain ⟨g,acc,hg,val,keep,ix,rr⟩:=packed_energy c rfl
  let out:MachineState:={g with pc:=1,memory:=Function.update g.memory (g.indices 187406) (g.registers 10)}
  have wr:execute putEnergy 1 {g with pc:=0}=some out:=by simp [putEnergy,execute,step,out]
  have hw:Halted putEnergy out:=rfl
  have joint:=execute_sequence _ _ _ _ _ _ _ acc hg wr
  have all:=execute_sequence _ _ _ _ _ _ _ go hb joint
  have dg:c.indices 106=a.indices 187401:=d
  have pos:g.indices 187406=a.indices 187403+a.indices 187404:=(ix _ (by decide)).trans dest
  refine ⟨_,?_,halted_sequence _ _ _ (halted_sequence _ _ _ hw),?_,?_⟩
  · rw [show 10*a.indices 187401+17=7+1+(10*c.indices 106+7+1+1) by rw [dg];omega];exact all
  · change Function.update g.memory (g.indices 187406) (g.registers 10)=_
    rw [pos,val,keep];change Function.update b.memory _ (wordEnergy b.memory (b.indices 105) (2*b.indices 106))=_
    rw [mem,ptr,d]
  · intro k hi ne;exact (ix _ (by omega)).trans (idx k hi ne)
end NLARootBatch.ExactHead
end
