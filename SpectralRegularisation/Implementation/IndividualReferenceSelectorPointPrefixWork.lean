module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPointAuxWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPointCacheWork

@[expose] public section

/-! The actual setup, first distance and seed copy construct the initial
scan invariant in 24 charged ticks, including all three return transfers. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorPointPrefix
open DeterministicSpectralRegularisation NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorGapMath NLAIndividualReferenceSelectorPointProgram
  NLAIndividualReferenceSelectorPointAux NLAIndividualReferenceSelectorPointCache

def prefixState (initial : MachineState) : MachineState :=
  {seeded (NLAIndividualReferenceSelectorDistance.finished
    (NLAIndividualReferenceSelectorPointSetup.finished initial)) with pc:=address 3}

theorem prefix_cache (initial : MachineState) : Cache initial 0 (prefixState initial) := by
  let setup:=NLAIndividualReferenceSelectorPointSetup.finished initial
  let dist:=NLAIndividualReferenceSelectorDistance.finished setup
  have hSetup:=NLAIndividualReferenceSelectorPointSetup.finished_values initial
  have hSetupMeta (i : ℕ) (hi : StableIndex i) : setup.indices i=initial.indices i :=
    NLAIndividualReferenceSelectorPointSetup.finished_indices initial i
      (by unfold StableIndex at hi;omega) (by unfold StableIndex at hi;omega)
      (by unfold StableIndex at hi;omega) (by unfold StableIndex at hi;omega)
      (by unfold StableIndex at hi;omega) (by unfold StableIndex at hi;omega)
  have hDistMeta (i : ℕ) (hi : StableIndex i) : dist.indices i=setup.indices i :=
    NLAIndividualReferenceSelectorDistance.finished_indices setup i
      (by unfold StableIndex at hi;omega) (by unfold StableIndex at hi;omega)
      (by unfold StableIndex at hi;omega)
  have hNodes : setup.indices 114101=initial.indices 114101 := hSetupMeta _ (by unfold StableIndex;decide)
  have hCenter : setup.indices 114106=initial.indices 114106 := hSetupMeta _ (by unfold StableIndex;decide)
  have hMemory : setup.memory=initial.memory := rfl
  have hDistance : NLAIndividualReferenceSelectorDistance.distanceValue setup=
      distanceSq initial.memory (initial.indices 114101) (initial.indices 114106)
        (firstOther (initial.indices 114106)) := by
    have h:=NLAIndividualReferenceSelectorDistance.distanceValue_meaning setup (initial.indices 114106)
      (by rw [hMemory,hNodes];exact hSetup.2.2.2.1)
      (by rw [hMemory,hNodes];exact hSetup.2.2.2.2)
    rw [hMemory,hNodes,hSetup.2.2.1] at h
    exact h
  change Cache initial 0 {seeded dist with pc:=address 3}
  constructor
  · intro i hi
    have hne : i≠114110 := by unfold StableIndex at hi;omega
    change (seeded dist).indices i=initial.indices i
    simp only [seeded,Function.update_apply,hne,if_false]
    exact (hDistMeta i hi).trans (hSetupMeta i hi)
  · change (seeded dist).indices 114131=1
    simpa only [seeded,Function.update_apply,show (114131:ℕ)≠114110 by decide,if_false] using
      (NLAIndividualReferenceSelectorDistance.finished_indices setup 114131 (by decide) (by decide) (by decide)).trans hSetup.1
  · change (seeded dist).indices 114132=2
    simpa only [seeded,Function.update_apply,show (114132:ℕ)≠114110 by decide,if_false] using
      (NLAIndividualReferenceSelectorDistance.finished_indices setup 114132 (by decide) (by decide) (by decide)).trans hSetup.2.1
  · simp [seeded]
  · change (seeded dist).registers 0=_
    have h:=NLAIndividualReferenceSelectorDistance.finished_registers setup 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa only [seeded,Function.update_apply,show (0:ℕ)≠8 by decide,if_false] using h.trans hSetup.2.2.2.1
  · change (seeded dist).registers 1=_
    have h:=NLAIndividualReferenceSelectorDistance.finished_registers setup 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa only [seeded,Function.update_apply,show (1:ℕ)≠8 by decide,if_false] using h.trans hSetup.2.2.2.2
  · change (seeded dist).registers 8=_
    simpa only [seeded,Function.update_self,scan] using
      (NLAIndividualReferenceSelectorDistance.finished_value setup).trans hDistance
  · rfl
  · intro i hi
    have hne : i≠8 := by omega
    change (seeded dist).registers i=initial.registers i
    simp only [seeded,Function.update_apply,hne,if_false]
    exact (NLAIndividualReferenceSelectorDistance.finished_registers setup i
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (NLAIndividualReferenceSelectorPointSetup.finished_registers initial i (by omega))

theorem prefix_execute (initial : MachineState) (hp : initial.pc=0) :
    execute pointProgram 24 initial=some (prefixState initial) := by
  let s1:=callResult 1 (NLAIndividualReferenceSelectorPointSetup.finished {initial with pc:=0})
  let s2:=callResult 2 (NLAIndividualReferenceSelectorDistance.finished {s1 with pc:=0})
  have he1:=execute_call 0 1 NLAIndividualReferenceSelectorPointSetup.setupProgram (by decide) rfl
    initial _ (by simpa only [address_zero] using hp) 9
    (NLAIndividualReferenceSelectorPointSetup.program_correct {initial with pc:=0} rfl)
    (NLAIndividualReferenceSelectorPointSetup.program_halted _)
  have hValues:=NLAIndividualReferenceSelectorPointSetup.finished_values {initial with pc:=0}
  have he2:=execute_call 1 2 NLAIndividualReferenceSelectorDistance.distanceProgram (by decide) rfl
    s1 _ rfl 10 (NLAIndividualReferenceSelectorDistance.program_correct {s1 with pc:=0} rfl hValues.1 hValues.2.1)
    (NLAIndividualReferenceSelectorDistance.program_halted _)
  have he3:=execute_call 2 3 seedProgram (by decide) rfl s2 _ rfl 2
    (seed_correct {s2 with pc:=0} rfl) (seed_halted _)
  change execute pointProgram (10+(11+3)) initial=some (prefixState initial)
  rw [execute_add,he1,Option.bind_some,execute_add,he2,Option.bind_some]
  exact he3

theorem prefix_pc (initial : MachineState) : (prefixState initial).pc=address 3 := rfl

end NLAIndividualReferenceSelectorPointPrefix
end
