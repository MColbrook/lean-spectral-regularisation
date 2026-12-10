module

public import SpectralRegularisation.Implementation.RootBatchFirstTrueHeadComputationWork
public import SpectralRegularisation.Implementation.RootBatchMaterializeRecordedProxyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Log.Correction
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootBatch.Pairing
  NLARootBatch.ExactHead NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather NLARootBatch.ReferenceTransport
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData NLALocalIterationCandidateData NLARootIndividualReference
def arrange (trial:ℕ):List Assignment:=[.literal 187749 0,.add 0 187200 187749,.add 1 181210 187749,.add 2 181211 187749,
  .add 15 187170 187749,.add 16 181212 187749,.add 17 187173 187749,.add 18 181213 187749,.add 19 113707 187749,
  .add 20 120002 187749,.add 21 120003 187749,.add 139996 trial 187749,.add 139997 187736 187749]
theorem prepare_terminal_words {n r l d F G:ℕ}{D:SourceData n r l}{z:Fin n→ℂ}{pick:Selected D z}{lv:Fin n→ℕ}{R:Bool→CMatrix n}
    (a:MachineState)(pc:a.pc=0)(head:HeadMemory D z pick lv R d F G a)(call:CallSource D z a)(trial:ℕ)
    (safe:trial∉[187749,0,1,2,15,16,17,18,19,20,21]):
    let f:=run (arrange trial) a
    execute (program (arrange trial)) 13 a=some f ∧ Halted (program (arrange trial)) f ∧
    Inputs n r l (a.indices 187170) (a.indices 181212) (a.indices 187173) (a.indices 181213) (a.indices 113707) (a.indices 120002) (a.indices 120003) (a.indices 31) f ∧
    Stored D (a.indices 187170) (a.indices 181212) (a.indices 187173) (a.indices 181213) (a.indices 120002) (a.indices 120003) f ∧
    Live n r l (a.indices 187170) (a.indices 181212) (a.indices 187173) (a.indices 181213) (a.indices 113707) (a.indices 120002) (a.indices 120003) (a.indices 31) ∧
    vectorWords n f.memory (a.indices 113707)=z ∧ f.indices 139996=a.indices trial ∧ f.indices 139997=a.indices 187736 ∧
    f.memory=a.memory ∧ f.registers=a.registers ∧ (∀i,32 ≤ i → i ∉ [187749,139996,139997] → f.indices i=a.indices i):=by
  intro f
  have pre:=program_correct (arrange trial) a pc
  have fm:f.memory=a.memory:=run_memory _ _
  have io:Inputs n r l (a.indices 187170) (a.indices 181212) (a.indices 187173) (a.indices 181213) (a.indices 113707) (a.indices 120002) (a.indices 120003) (a.indices 31) f:=by
    constructor <;> simp [f,arrange,run,applyAssignment,value,destination,call.order,head.numer.right_rank,head.numer.left_rank]
  have storage:Stored D (a.indices 187170) (a.indices 181212) (a.indices 187173) (a.indices 181213) (a.indices 120002) (a.indices 120003) f:=by
    constructor
    · rw [fm];exact call.words.eigenvalues
    · rw [fm];exact head.numer.q
    · rw [fm];exact call.words.middleFactor
    · rw [fm];exact head.numer.left
    · rw [fm];exact head.source.physical_right
    · rw [fm];exact head.source.physical_left
  have spans:Live n r l (a.indices 187170) (a.indices 181212) (a.indices 187173) (a.indices 181213) (a.indices 113707) (a.indices 120002) (a.indices 120003) (a.indices 31):=by
    refine ⟨call.lambda,head.numer.right_span.trans head.bound,?_,head.numer.left_span.trans head.bound,call.queries,?_,head.source.left.trans head.source.live⟩
    · simpa [Nat.mul_assoc] using call.f
    · exact (Nat.le_add_right _ _).trans (head.source.right.trans head.source.live)
  have tr:f.indices 139996=a.indices trial:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
    simp [f,arrange,run,applyAssignment,destination,value,Function.update_of_ne (show trial≠187749 by omega),Function.update_of_ne (show trial≠0 by omega),Function.update_of_ne (show trial≠1 by omega),Function.update_of_ne (show trial≠2 by omega),Function.update_of_ne (show trial≠15 by omega),Function.update_of_ne (show trial≠16 by omega),Function.update_of_ne (show trial≠17 by omega),Function.update_of_ne (show trial≠18 by omega),Function.update_of_ne (show trial≠19 by omega),Function.update_of_ne (show trial≠20 by omega),Function.update_of_ne (show trial≠21 by omega)]
  have px:f.indices 139997=a.indices 187736:=by simp [f,arrange,run,applyAssignment,destination,value]
  refine ⟨pre.1,pre.2.1,io,storage,spans,fm.symm ▸ call.target,tr,px,fm,run_reals _ _,?_⟩
  intro i hi excluding
  apply run_index_outside
  simp [arrange,destination];simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at excluding;omega
end NLARootBatch.Log.Correction
end
