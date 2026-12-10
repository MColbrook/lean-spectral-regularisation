module

public import SpectralRegularisation.Implementation.BatchedCoreRhsBatchLoopExecutionWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreRhsBatchLoopCaller
open DeterministicSpectralRegularisation
open NLABatchedCoreTwoProductData NLABatchedCoreRhsBatchData NLABatchedCoreRhsBatchCache
open NLABatchedCoreRhsBatchLoopData NLABatchedCoreRhsBatchLoopInvariant
open NLABatchedCoreRhsBatchLoopProgram NLABatchedCoreRhsBatchLoopExecution
variable {q R : ℕ}

theorem rhsLoopProgram_in_caller (before after : Program) (stop : Instruction)
    (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 2 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (v : NLABatchedCoreRhsBatchLoopData.Valid L) (s : MachineState)
    (hpc : s.pc=before.length) (hc : Cached L s) :
    ∃ ticks t, execute (embedProgram before (rhsLoopProgram K scheme) after stop) ticks s=some t ∧
      (embedProgram before (rhsLoopProgram K scheme) after stop)[t.pc]?=some stop ∧
      t.pc=before.length+address K scheme 3 ∧ Cached L t ∧ t.indices 22000=L.beta ∧
      ticks ≤ batches L*roundBudget K q R L+3 ∧ Updated L s.memory t.memory ∧
      (∀ z,z<tileBase L → t.memory z=s.memory z) ∧ MemoryFrame K q R L s.memory t.memory ∧
      (∀ i,22100 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  have hc0 : Cached L initial := cached_transfer L s initial hc (fun _ _ _ => rfl)
  obtain ⟨ticks,u,he,hh,hp,hu,hs,ht,hupdated,hm,hframe,hi,hr⟩:=
    rhsLoopProgram_correct K scheme hK hq L v initial rfl hc0
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length u,?_,?_,?_,?_,hs,ht,hupdated,hm,hframe,hi,hr⟩
  · simpa only [hStart] using
      embedProgram_execute before (rhsLoopProgram K scheme) after stop ticks initial u he
  · exact embedProgram_halt_target before (rhsLoopProgram K scheme) after stop u hh
  · change before.length+u.pc=before.length+address K scheme 3
    rw [hp]
  · exact cached_transfer L u _ hu (fun _ _ _ => rfl)

end NLABatchedCoreRhsBatchLoopCaller
