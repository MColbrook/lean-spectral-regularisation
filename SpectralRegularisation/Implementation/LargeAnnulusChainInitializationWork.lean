module

public import SpectralRegularisation.Implementation.LargeAnnulusChainCallsWork

@[expose] public section

/-! Executed ordinary-input chain prefix. It caches the actual query
arguments, runs the charged ceil-log depth code, initializes the physical
countdown and reaches the first iteration. No depth or logarithm is an input.
All reals and memory are retained; Nat scratch is explicitly listed. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusChainInitialization
open DeterministicSpectralRegularisation NLALargeAnnulusChainCalls
  NLALargeAnnulusChainProgram NLAAnnulusChainDepthMachine

theorem initial_prefix (radix m B source arena : ℕ) (initial : MachineState)
    (hpc : initial.pc=0) (hM : initial.indices 0=m) (hSource : initial.indices 15=source)
    (hArena : initial.indices 17=arena) (hB : initial.indices 197=B) :
    ∃ ready,execute (chainProgram radix) (3*Nat.clog 2 (100*(m+3))+19) initial=some ready ∧
      ready.pc=address radix 2 ∧ ready.indices 30030=2+Nat.clog 2 (100*(m+3)) ∧
      Metadata m B source arena ready ∧ ready.indices 0=m ∧ ready.indices 15=source ∧
      ready.indices 17=arena ∧ ready.indices 197=B ∧ ready.memory=initial.memory ∧
      ready.registers=initial.registers ∧
      (∀ i,i∉[100,102,103,104,105,30000,30001,30002,30003,
        30020,30021,30022,30023,30024,30025,30030] → ready.indices i=initial.indices i) := by
  let setup:=NLANaturalIndexCode.run NLALargeAnnulusChainPreparation.setupAssignments {initial with pc:=0}
  obtain ⟨hSetup,hSetupHalt,hSetupPc,hZero,hOne,hCacheM,hCacheS,hCacheA,hCacheB,hMemory,hReals⟩:=
    NLALargeAnnulusChainPreparation.setupProgram_correct {initial with pc:=0} rfl
  have hAt0 : initial.pc=address radix 0 := by simpa [address] using hpc
  have hFirst:=execute_call radix 0 NLALargeAnnulusChainPreparation.setupProgram (by decide) rfl
    initial setup hAt0 6 hSetup hSetupHalt
  let prepared:=returned radix 0 setup
  have hPreparedPc : prepared.pc=address radix 1:=rfl
  have hPreparedMeta : Metadata m B source arena prepared := by
    change setup.indices 30000=m ∧ setup.indices 30001=source ∧ setup.indices 30002=arena ∧
      setup.indices 30003=B ∧ setup.indices 30024=0 ∧ setup.indices 30025=1
    exact ⟨hCacheM.trans hM,hCacheS.trans hSource,hCacheA.trans hArena,hCacheB.trans hB,hZero,hOne⟩
  have hPreparedIdx : ∀ i,i∉[30000,30001,30002,30003,30024,30025] →
      prepared.indices i=initial.indices i := by
    intro i hi
    change setup.indices i=initial.indices i
    exact NLALargeAnnulusChainPreparation.setup_index_frame {initial with pc:=0} i hi
  have hPreparedMemory : prepared.memory=initial.memory:=hMemory
  have hPreparedReals : prepared.registers=initial.registers:=hReals
  obtain ⟨middle,hDepth,hDepthHalt,hDepthPc,hDepthJ,hDepthM,hDepthLowM,hDepthSource,
    hDepthMemory,hDepthReals,hDepthIdx⟩:=
      depthProgram_correct m {prepared with pc:=0} rfl hPreparedMeta.1
  have hSecond:=execute_call radix 1 depthProgram (by decide) rfl prepared middle
    hPreparedPc (3*Nat.clog 2 (100*(m+3))+11) hDepth hDepthHalt
  have hMidZero : middle.indices 30024=0:=
    (hDepthIdx 30024 (by decide)).trans hPreparedMeta.2.2.2.2.1
  have hMidOne : middle.indices 30025=1:=
    (hDepthIdx 30025 (by decide)).trans hPreparedMeta.2.2.2.2.2
  have hReturn:=returned_initialized radix middle hMidZero
  let ready:=returned radix 1 middle
  have hReadyMeta : Metadata m B source arena ready := by
    change middle.indices 30000=m ∧ middle.indices 30001=source ∧ middle.indices 30002=arena ∧
      middle.indices 30003=B ∧ middle.indices 30024=0 ∧ middle.indices 30025=1
    exact ⟨hDepthM,(hDepthIdx 30001 (by decide)).trans hPreparedMeta.2.1,
      (hDepthIdx 30002 (by decide)).trans hPreparedMeta.2.2.1,
      (hDepthIdx 30003 (by decide)).trans hPreparedMeta.2.2.2.1,hMidZero,hMidOne⟩
  have hReadyM : ready.indices 0=m:=
    hDepthLowM.trans ((hPreparedIdx 0 (by decide)).trans hM)
  have hReadySource : ready.indices 15=source:=
    hDepthSource.trans ((hPreparedIdx 15 (by decide)).trans hSource)
  have hReadyArena : ready.indices 17=arena:=
    (hDepthIdx 17 (by decide)).trans ((hPreparedIdx 17 (by decide)).trans hArena)
  have hReadyB : ready.indices 197=B:=
    (hDepthIdx 197 (by decide)).trans ((hPreparedIdx 197 (by decide)).trans hB)
  have hRun : execute (chainProgram radix)
      (7+(3*Nat.clog 2 (100*(m+3))+11+1)) initial=some ready := by
    rw [execute_add,hFirst,Option.bind_some]
    exact hSecond
  refine ⟨ready,?_,hReturn.1,hReturn.2.trans hDepthJ,hReadyMeta,hReadyM,hReadySource,
    hReadyArena,hReadyB,hDepthMemory.trans hPreparedMemory,hDepthReals.trans hPreparedReals,?_⟩
  · simpa only [show 7+(3*Nat.clog 2 (100*(m+3))+11+1)=
        3*Nat.clog 2 (100*(m+3))+19 by omega] using hRun
  · intro i hi
    have hNe : i≠30030 := by
      intro hEq
      apply hi
      subst i
      decide
    have hSetupNot : i∉[30000,30001,30002,30003,30024,30025] := by
      intro hMem
      apply hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hMem
      rcases hMem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hDepthNot : i∉[100,102,103,104,105,30020,30021,30022,30023] := by
      intro hMem
      apply hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hMem
      rcases hMem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (returned_index_frame radix 1 middle i hNe).trans
      ((hDepthIdx i hDepthNot).trans (hPreparedIdx i hSetupNot))

end NLALargeAnnulusChainInitialization
end
