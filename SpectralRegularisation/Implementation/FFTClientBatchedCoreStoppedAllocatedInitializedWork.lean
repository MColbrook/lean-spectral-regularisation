module

/- Attributed source port of BatchedCoreStoppedAllocatedInitializedWork; original pinned source SHA256 daf5d47740641143c060baff6f0b00de2c1cda061d05e27df23cca706ddb6e2d. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedInitializedExecutionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedAllocatedInitialized
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedRootStorage NLAFFTClientBatchedCoreStoppedCache
open NLAFFTClientBatchedCoreStoppedAllocationData NLAFFTClientBatchedCoreStoppedAllocationProgram
open NLAFFTClientBatchedCoreStoppedInitializedExecution NLAFFTClientBatchedCoreLeafRepackAlgebra
variable {q R : ℕ}

def allocatedInitializedProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  sequenceProgram allocationProgram (initializedProgram K scheme)

theorem allocatedInitializedProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (depth : ℕ)
    (hDepth : L.halfPrecision=2^depth) (s : MachineState) (hp : s.pc=0) (hi : Inputs L s)
    (ha : L.alpha ≤ L.halfPrecision)
    (hU : L.weights+2*(L.alpha*L.weightCount) ≤ L.buffer)
    (hV : L.left+2*(L.alpha*L.halfPrecision) ≤ L.buffer)
    (hW : L.right+2*(L.beta*L.halfPrecision) ≤ L.buffer) :
    ∃ ticks t,execute (allocatedInitializedProgram K scheme) ticks s=some t ∧
      Halted (allocatedInitializedProgram K scheme) t ∧
      ticks ≤ NLAFFTClientBatchedCoreStoppedRoot.rootClock K q R (allocated L) depth+
        L.beta*(8*L.outputCount+41)+137 ∧ RootCached (allocated L) t ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue (allocated L) t.memory col.val k=
          (sourcePackedLeaf (allocated L) s.memory col).coeff k) ∧
      (∀ z,z<fresh L → t.memory z=s.memory z) ∧
      (∀ i,27000 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  have hN : 0<L.halfPrecision := by rw [hDepth];positivity
  obtain ⟨a,ea,haStop,_pa,ia,va,ma,ra,ja⟩:=
    allocationProgram_correct L s hp hi hN ha hU hV hW
  have hi0 : Inputs (allocated L) {a with pc:=0} := NLAFFTClientBatchedCoreInputState.core_inputs_pc _ a ia 0
  obtain ⟨tt,b,eb,hb,ct,cb,ub,mb,ib,rb⟩:=initializedProgram_correct K scheme hK hq
    (allocated L) va depth hDepth {a with pc:=0} rfl hi0
  let t:=relocateState allocationProgram.length b
  have he:=execute_sequence allocationProgram (initializedProgram K scheme) s a b 30 tt ea haStop eb
  have ht : Halted (allocatedInitializedProgram K scheme) t := halted_sequence _ _ b hb
  have cbT : RootCached (allocated L) t :=
    NLAFFTClientBatchedCoreStoppedZeroSetup.cache_transfer (allocated L) b t cb (fun _ _=>rfl)
  refine ⟨30+1+tt,t,he,ht,by simpa only [allocated] using (show 30+1+tt ≤
    NLAFFTClientBatchedCoreStoppedRoot.rootClock K q R (allocated L) depth+
      (allocated L).beta*(8*(allocated L).outputCount+41)+137 by omega),cbT,?_,?_,?_,?_⟩
  · intro col k hk
    have h:=ub col k hk
    rw [ma] at h
    exact h
  · intro z hz
    exact (mb z hz).trans (congrFun ma z)
  · intro i his
    exact (ib i his).trans (ja i his)
  · intro i his
    exact (rb i his).trans (congrFun ra i)

end NLAFFTClientBatchedCoreStoppedAllocatedInitialized
