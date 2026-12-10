module

public import SpectralRegularisation.Implementation.BatchedCoreSharedLowerCallerWork
public import SpectralRegularisation.Implementation.BatchedCoreLowerCanonicalAlgebraWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreSharedLowerCorrectness
open DeterministicSpectralRegularisation
open NLABatchedCoreTwoProductData NLABatchedCoreRhsBatchCache
open NLABatchedCoreSharedLowerProgram NLABatchedCoreSharedLowerExecution
open NLABatchedCoreLowerCanonicalAlgebra
variable {q R : ℕ}

def Updated (L : Layout) (initial memory : ℕ → ℝ) : Prop :=
  ∀ col<L.beta,∀ k<L.outputCount,
    NLABatchedCoreRhsBatchLoopInvariant.outputValue L memory col k=
      NLABatchedCoreRhsBatchLoopInvariant.outputValue L initial col k+
        (canonicalLower L initial col).coeff k

theorem canonical_updated (L : Layout) (initial memory : ℕ → ℝ) (hMode : L.mode=0)
    (hPrecision : 0<L.halfPrecision) (h : NLABatchedCoreSharedLowerExecution.Updated L initial memory) :
    Updated L initial memory := by
  intro col hc k hk
  have hu:=h col hc k hk
  rwa [originalContribution_eq_canonicalLower L initial hMode hPrecision col] at hu

theorem sharedLowerProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 2 ≤ K) (hq : 2 ≤ q) (L : Layout) (hMode : L.mode=0)
    (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) (v : Valid L) :
    ∃ ticks t, execute (sharedLowerProgram K scheme) ticks s=some t ∧ Halted (sharedLowerProgram K scheme) t ∧
      t.pc=address K scheme 2 ∧ Cached L t ∧ t.indices 22000=L.beta ∧ ticks ≤ sharedClock K q R L ∧
      Updated L s.memory t.memory ∧ (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      MemoryFrame K q R L s.memory t.memory ∧
      (∀ i,22100 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,he,hh,hp,hc,hs,ht,hu,_,_,hm,hf,hi',hr⟩:=
    NLABatchedCoreSharedLowerExecution.sharedLowerProgram_correct K scheme hK hq L hMode s hpc hi v
  exact ⟨ticks,t,he,hh,hp,hc,hs,ht,canonical_updated L s.memory t.memory hMode v.first.precision_pos hu,hm,hf,hi',hr⟩

theorem sharedLowerProgram_in_caller (before after : Program) (stop : Instruction)
    (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 2 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (hMode : L.mode=0) (s : MachineState) (hpc : s.pc=before.length)
    (hi : Inputs L s) (v : Valid L) :
    ∃ ticks t, execute (embedProgram before (sharedLowerProgram K scheme) after stop) ticks s=some t ∧
      (embedProgram before (sharedLowerProgram K scheme) after stop)[t.pc]?=some stop ∧
      t.pc=before.length+address K scheme 2 ∧ Cached L t ∧ t.indices 22000=L.beta ∧ ticks ≤ sharedClock K q R L ∧
      Updated L s.memory t.memory ∧ (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      MemoryFrame K q R L s.memory t.memory ∧
      (∀ i,22100 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,he,hh,hp,hc,hs,ht,hu,_,_,hm,hf,hi',hr⟩:=
    NLABatchedCoreSharedLowerCaller.sharedLowerProgram_in_caller before after stop K scheme hK hq L hMode s hpc hi v
  exact ⟨ticks,t,he,hh,hp,hc,hs,ht,canonical_updated L s.memory t.memory hMode v.first.precision_pos hu,hm,hf,hi',hr⟩

end NLABatchedCoreSharedLowerCorrectness
