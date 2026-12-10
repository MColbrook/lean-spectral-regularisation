module

public import SpectralRegularisation.Implementation.RootBatchFastCofactorSourceABIWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace NLARootBatch.Pairing
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.FactoredPerturbation
def cofactorAdjointArgs:List Assignment:=[.literal 3 0,.add 187200 180000 3,.add 187201 181210 3,.add 187202 181211 3,
 .add 187170 120004 3,.add 187171 181212 3,.add 187173 17 3,.add 184100 180000 3,.add 184101 181211 3,.add 184102 181213 3]
def cofactorAdjointEnd:List Assignment:=[.literal 3 0,.add 187172 184103 3]
def fastInitialAdjoint:=sequenceProgram (program cofactorAdjointArgs) (sequenceProgram freshAdjoint (program cofactorAdjointEnd))
structure InitialAdjointPorts (a c:MachineState):Prop where
  order:c.indices 187200=a.indices 180000
  r:c.indices 187201=a.indices 181210
  s:c.indices 187202=a.indices 181211
  pole:c.indices 187170=a.indices 120004
  q:c.indices 187171=a.indices 181212
  f:c.indices 187173=a.indices 17
  rows:c.indices 184100=a.indices 180000
  cols:c.indices 184101=a.indices 181211
  source:c.indices 184102=a.indices 181213
theorem enter_fast_adjoint (a:MachineState) (pc:a.pc=0):∃ c,execute (program cofactorAdjointArgs) 10 a=some c ∧ Halted (program cofactorAdjointArgs) c ∧
    c.memory=a.memory ∧ c.registers=a.registers ∧ InitialAdjointPorts a c ∧
    ∀ k,k∉cofactorAdjointArgs.map destination → c.indices k=a.indices k:=by
  let c:=run cofactorAdjointArgs a
  obtain ⟨go,h,_⟩:=program_correct cofactorAdjointArgs a pc
  refine ⟨c,go,h,run_memory _ _,run_reals _ _,?_,?_⟩
  · constructor <;> simp [c,cofactorAdjointArgs,run,applyAssignment,destination,value]
  · intro k skip;apply run_index_outside;intro z hz eq;exact skip (List.mem_map.mpr ⟨z,hz,eq.symm⟩)
theorem finish_fast_adjoint (a:MachineState) (pc:a.pc=0):∃ c,execute (program cofactorAdjointEnd) 2 a=some c ∧ Halted (program cofactorAdjointEnd) c ∧
    c.memory=a.memory ∧ c.registers=a.registers ∧ c.indices 187172=a.indices 184103 ∧
    ∀ k,3<k → k≠187172 → c.indices k=a.indices k:=by
  let c:=run cofactorAdjointEnd a
  obtain ⟨go,h,_⟩:=program_correct cofactorAdjointEnd a pc
  refine ⟨c,go,h,run_memory _ _,run_reals _ _,?_,?_⟩
  · simp [c,cofactorAdjointEnd,run,applyAssignment,destination,value]
  · intro k hi ne;apply run_index_outside;simp [cofactorAdjointEnd,destination];omega
theorem adjoint_keeps_queries {a f:MachineState} {t:ℕ} (go:execute freshAdjoint t a=some f):f.indices 113707=a.indices 113707:=by
  apply execute_keeps_index _ _ _ _ _ _ go;unfold programKeepsIndex;decide +kernel
end NLARootBatch.Pairing
end
