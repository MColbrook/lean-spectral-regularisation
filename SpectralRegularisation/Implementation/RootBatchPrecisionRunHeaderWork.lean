module

public import SpectralRegularisation.Implementation.RootBatchDirectoryRealFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.PrecisionGroups
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Packed

def runHeaderSetup : List Assignment := [
  .literal 180014 0,.add 180010 180000 180014,
  .mul 133005 180000 180004,.add 133005 180002 133005]
def runHeaderFields : List (ℕ × ℕ) := [(0,180000),(2,180002)]
def readRunHeader := sequenceProgram (program runHeaderSetup) (readRealFields runHeaderFields)

/-- Read the first record's actual key and bit payload and retain its start.
This does not infer or recompute the precision from a mathematical oracle. -/
theorem read_run_header (a : MachineState) (pc : a.pc = 0) (three : a.indices 180004 = 3) :
    ∃ f, execute readRunHeader 15 a = some f ∧ Halted readRunHeader f ∧ f.memory = a.memory ∧
      f.indices 180010 = a.indices 180000 ∧ f.indices 180014 = 0 ∧
      f.registers 180000 = a.memory (a.indices 180002+3*a.indices 180000) ∧
      f.registers 180002 = a.memory (a.indices 180002+3*a.indices 180000+2) ∧
      (∀ k, 132700 ≤ k → k ≠ 180010 → k ≠ 180014 → k ≠ 133005 → f.indices k = a.indices k) ∧
      (∀ k, 132700 ≤ k → k ≠ 180000 → k ≠ 180002 → f.registers k = a.registers k) ∧
      f.indices 31 = a.indices 31 := by
  obtain ⟨first,halt,_⟩ := program_correct runHeaderSetup a pc
  let c := {run runHeaderSetup a with pc := 0}
  obtain ⟨f,second,stop,words,memory,indices,reals,front⟩ :=
    transfer_real_fields runHeaderFields c rfl (by decide +kernel)
  have source : c.indices 133005 = a.indices 180002+3*a.indices 180000 := by
    simp [c,run,runHeaderSetup,applyAssignment,destination,value,three,Nat.mul_comm]
  have old : c.memory = a.memory := run_memory _ _
  have keep (k : ℕ) (notStart : k ≠ 180010) (notZero : k ≠ 180014) (notAddress : k ≠ 133005) :
      c.indices k = a.indices k := by
    simp [c,run,runHeaderSetup,applyAssignment,destination,value,
      Function.update_of_ne notStart,Function.update_of_ne notZero,Function.update_of_ne notAddress]
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ first halt second,halted_sequence _ _ _ stop,
    memory.trans old,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (indices _ (by decide)).trans (by simp [c,run,runHeaderSetup,applyAssignment,destination,value])
  · exact (indices _ (by decide)).trans (by simp [c,run,runHeaderSetup,applyAssignment,destination,value])
  · have read := words (0,180000) (by simp [runHeaderFields])
    simpa only [relocateState,source,old,Nat.add_zero] using read
  · have read := words (2,180002) (by simp [runHeaderFields])
    simpa only [relocateState,source,old] using read
  · intro k large ns nz na
    exact (indices k large).trans (keep k ns nz na)
  · intro k large nk nb
    have absent : k ∉ runHeaderFields.map Prod.snd := by simp [runHeaderFields,nk,nb]
    exact (reals k absent).trans (congrFun (run_reals runHeaderSetup a) k)
  · exact front.trans (keep 31 (by decide) (by decide) (by decide))

end NLARootBatch.PrecisionGroups
end
