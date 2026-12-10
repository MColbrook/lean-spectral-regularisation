module

public import SpectralRegularisation.Implementation.RootSeedPairCoefficientsMetadataWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedPairCoefficients
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def pairProgram : Program :=
  sequenceProgram NLARootPairNormalisation.normalisationProgram coefficientProgram

theorem pairProgram_correct (s : MachineState) (hpc : s.pc=0) :
    ∃t f,execute pairProgram t s=some f ∧ Halted pairProgram f ∧ t ≤ 7*s.indices 0+121 ∧ Output s f := by
  obtain ⟨tn,u,heN,hhN,htN,hN⟩:=NLARootPairNormalisation.normalisationProgram_correct s hpc
  have hSafe : u.registers 16=0 ∨ u.registers 9≠0:=safe_after_normalisation hN
  obtain ⟨tc,v,heC,hhC,htC,hC⟩:=coefficientProgram_correct {u with pc:=0} rfl hSafe
  let f:=relocateState NLARootPairNormalisation.normalisationProgram.length v
  have hLow : ∀r, r < 60 → f.registers r=u.registers r:=fun r hr => hC.registers r (Or.inl hr)
  have hCore : NLARootPairNormalisation.Core s f:=
    core_low_transfer hN.toCore (fun r hr => hLow r (by omega))
  have he:=execute_sequence NLARootPairNormalisation.normalisationProgram coefficientProgram
    s u v tn tc heN hhN heC
  refine ⟨tn+1+tc,f,he,halted_sequence _ _ _ hhC,by omega,?_⟩
  refine ⟨hCore,hC.memory.trans hN.memory,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact (congrFun hC.indices i).trans (hN.indices i hi)
  · intro r hr
    exact (hC.registers r (Or.inr hr)).trans (hN.reals r (by omega))
  · simpa only [hLow 17 (by decide)] using hN.nonnegative
  · simpa only [hLow 17 (by decide)] using hN.zero_iff
  · simpa only [hLow 17 (by decide)] using hN.lowerEnergy
  · simpa only [hLow 17 (by decide)] using hN.upperEnergy
  · rw [show coefficients f.registers 60=coefficients v.registers 60 from rfl]
    simpa only [leftValues,hLow 16 (by decide),hLow 10 (by decide),hLow 11 (by decide),
      hLow 12 (by decide),hLow 13 (by decide)] using hC.left
  · rw [show coefficients f.registers 68=coefficients v.registers 68 from rfl]
    simpa only [rightValues,hLow 16 (by decide),hLow 14 (by decide),hLow 9 (by decide),
      hLow 10 (by decide),hLow 11 (by decide),hLow 12 (by decide),hLow 13 (by decide)] using hC.right

theorem pairProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc=before.length) :
    ∃t f,execute (embedProgram before pairProgram after stop) t s=some f ∧
      (embedProgram before pairProgram after stop)[f.pc]?=some stop ∧ t ≤ 7*s.indices 0+121 ∧ Output s f := by
  obtain ⟨t,u,he,hh,ht,hout⟩:=pairProgram_correct {s with pc:=0} rfl
  have he':=embedProgram_execute before pairProgram after stop t {s with pc:=0} u he
  have hEntry : relocateState before.length {s with pc:=0}=s := by
    cases s; simp_all [relocateState]
  rw [hEntry] at he'
  refine ⟨t,relocateState before.length u,he',
    embedProgram_halt_target before pairProgram after stop u hh,ht,?_⟩
  have g:=hout.toCore.relocate before.length
  have hCore : NLARootPairNormalisation.Core s (relocateState before.length u) :=
    ⟨g.original,g.scale,g.scaled0,g.scaled1,g.scaled2,g.scaled3,g.squareSum,g.flag,
      g.lower,g.upper,g.radius,g.normalised0,g.normalised1,g.normalised2,g.normalised3⟩
  exact ⟨hCore,hout.memory,hout.indices,hout.reals,
    hout.nonnegative,hout.zero_iff,hout.lowerEnergy,hout.upperEnergy,hout.left,hout.right⟩

end NLARootSeedPairCoefficients
end
