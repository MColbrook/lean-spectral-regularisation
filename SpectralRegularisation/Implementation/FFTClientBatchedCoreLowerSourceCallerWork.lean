module

/- Attributed source port of BatchedCoreLowerSourceCallerWork; original pinned source SHA256 18cbaa007f1b451c7126e755ef253acab772b9f755b2ff222d411b78057a2f81. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLowerSourceIdentityWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLowerSourceCaller
open DeterministicSpectralRegularisation NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreRhsBatchCache
open NLAFFTClientBatchedCoreSharedLowerProgram NLAFFTClientBatchedCoreSharedLowerExecution
open NLAFFTClientBatchedCoreLowerSourceIdentity
variable {q R : ℕ}

theorem sharedLowerProgram_source_in_caller (before after : Program) (stop : Instruction)
    (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (hMode : L.mode=0) (s : MachineState) (hpc : s.pc=before.length)
    (hi : Inputs L s) (v : Valid L) :
    ∃ ticks t, execute (embedProgram before (sharedLowerProgram K scheme) after stop) ticks s=some t ∧
      (embedProgram before (sharedLowerProgram K scheme) after stop)[t.pc]?=some stop ∧
      t.pc=before.length+address K scheme 2 ∧ Cached L t ∧ t.indices 22000=L.beta ∧ ticks ≤ sharedClock K q R L ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L t.memory col.val k=
          NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L s.memory col.val k+
            (sourceLower L s.memory col).coeff k) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧ MemoryFrame K q R L s.memory t.memory ∧
      (∀ i,22100 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,he,hh,hp,hc,hs,ht,hu,hm,hf,hi',hr⟩:=
    NLAFFTClientBatchedCoreSharedLowerCorrectness.sharedLowerProgram_in_caller before after stop K scheme hK hq L hMode s hpc hi v
  refine ⟨ticks,t,he,hh,hp,hc,hs,ht,?_,hm,hf,hi',hr⟩
  intro col k hk
  have h:=hu col.val col.isLt k hk
  rwa [canonicalLower_eq_sourceLower L s.memory col] at h

end NLAFFTClientBatchedCoreLowerSourceCaller
