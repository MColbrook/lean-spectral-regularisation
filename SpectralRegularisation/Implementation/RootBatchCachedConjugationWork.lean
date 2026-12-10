module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorConjugateCopyExecutionWork
public import SpectralRegularisation.Implementation.RootBatchRawCofactorScaleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
  NLALocalIterationLowNumeratorConjugateCopyData NLALocalIterationLowNumeratorConjugateCopyProgram

def cacheConjugateArgs : List Assignment := [.literal 132604 0,.add 119050 133030 132604,
  .add 119051 133031 132604,.add 119052 31 132604,.add 119053 133032 132604]
def conjugateCached := sequenceProgram (program cacheConjugateArgs) conjugateCopyProgram

/-- Read a complete ordinary complex block before writing its conjugate,
including an in-place destination. The temporary is beyond the frontier;
all persistent words beyond the specified destination are protected. -/
theorem conjugate_cached_block (a : MachineState) (pc : a.pc=0)
    (source : a.indices 133031+2*a.indices 133030≤a.indices 31)
    (dest : a.indices 133032+2*a.indices 133030≤a.indices 31) :
    ∃ t f,execute conjugateCached t a=some f ∧ Halted conjugateCached f ∧ t≤49*a.indices 133030+39 ∧
      (∀ k<a.indices 133030,NLAPolynomialDegree.readComplex f.memory (a.indices 133032) k=
        star (NLAPolynomialDegree.readComplex a.memory (a.indices 133031) k)) ∧
      (∀ x,x<a.indices 31 → (x<a.indices 133032 ∨ a.indices 133032+2*a.indices 133030≤x) → f.memory x=a.memory x) ∧
      f.indices 31=a.indices 31 ∧ (∀ k,132700≤k → f.indices k=a.indices k) ∧
      (∀ k,132700≤k → f.registers k=a.registers k) := by
  obtain ⟨prep,hp,_⟩:=NLANaturalIndexCode.program_correct cacheConjugateArgs a pc
  let c:={NLANaturalIndexCode.run cacheConjugateArgs a with pc:=0}
  have data : Inputs (a.indices 133030) (a.indices 133031) (a.indices 31) (a.indices 133032) c:=by
    constructor <;> simp [c,NLANaturalIndexCode.run,cacheConjugateArgs,applyAssignment,destination,value]
  obtain ⟨t,g,go,hh,cost,result⟩:=NLALocalIterationLowNumeratorConjugateCopyExecution.conjugateCopyProgram_correct
    (a.indices 133030) (a.indices 133031) (a.indices 31) (a.indices 133032) c rfl data source dest
  have mem : c.memory=a.memory:=run_memory _ _
  have arena : g.indices 31=a.indices 31:=by
    have keep:=execute_keeps_index conjugateCopyProgram 31 t c g (by unfold programKeepsIndex;decide +kernel) go
    simpa [c,NLANaturalIndexCode.run,cacheConjugateArgs,applyAssignment,destination,value] using keep
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep hp go,halted_sequence _ _ _ hh,?_,?_,?_,arena,?_,?_⟩
  · change 5+1+t≤_;unfold clock at cost;omega
  · intro k hk;simpa only [relocateState,mem] using result.words k hk
  · intro x hx apart;exact (result.memory x (Or.inl hx) apart).trans (congrFun mem x)
  · intro k hk
    have stable:=result.indices k (by unfold Outside;omega)
    have eq : c.indices k=a.indices k:=by
      have d0 : k≠132604:=by omega
      have d1 : k≠119050:=by omega
      have d2 : k≠119051:=by omega
      have d3 : k≠119052:=by omega
      have d4 : k≠119053:=by omega
      simp [c,NLANaturalIndexCode.run,cacheConjugateArgs,applyAssignment,destination,value,Function.update_of_ne d0,
        Function.update_of_ne d1,Function.update_of_ne d2,Function.update_of_ne d3,Function.update_of_ne d4]
    exact stable.trans eq
  · intro k hk;exact (result.registers k (by omega)).trans (congrFun (run_reals cacheConjugateArgs a) k)
end NLARootBatch.Packed
end
