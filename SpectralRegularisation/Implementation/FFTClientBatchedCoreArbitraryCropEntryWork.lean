module

/- Attributed source port of BatchedCoreArbitraryCropEntryWork; original pinned source SHA256 b850a9a92966d6b24149fff536e28dce664f75bfc2737ab0a9c412ff71fd211e. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreArbitraryCropSetupWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreArbitraryOrderIdentityWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreInputStateWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreArbitraryCropEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreArbitraryOrderData NLAFFTClientBatchedCoreArbitraryOrderSetup
open NLAFFTClientBatchedCoreArbitraryCrop NLAFFTClientBatchedCoreArbitraryCropSetup NLAFFTClientBatchedCoreArbitraryOrderIdentity
open NLAFFTClientBatchedCoreStoppedCache

def cropEntry : Program := sequenceProgram (program cropAssignments)
  NLABatchedPolynomialWindowProgram.panelProgram

theorem cropEntry_correct (L : Layout) (N depth : ℕ) (initial : ℕ → ℝ)
    (s : MachineState) (hp : s.pc=0) (hc : RootCached (core L N) s)
    (hpadded : PaddedCached L N depth s)
    (hSource : ∀ col : Fin L.beta,∀ k<L.outputCount+gap L N,
      NLAPolynomialDegree.readComplex s.memory (core L N).output
        (col.val*(L.outputCount+gap L N)+k)=
          (Polynomial.X^(gap L N)*resultPolynomial L initial col).coeff k)
    (hPrefix : ∀ z,z<L.buffer → s.memory z=initial z) :
    ∃ ticks t,execute cropEntry ticks s=some t ∧ Halted cropEntry t ∧
      ticks ≤ L.beta*(20*L.outputCount+41)+61 ∧
      t.indices 15=finalBase L N ∧
      t.indices 16=finalBase L N+2*L.outputCount*L.beta ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLAPolynomialDegree.readComplex t.memory (finalBase L N) (col.val*L.outputCount+k)=
          (resultPolynomial L initial col).coeff k) ∧
      (∀ z,z<L.buffer → t.memory z=initial z) ∧
      (∀ i,28000 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let a:=run cropAssignments s
  obtain ⟨ea,ha,_pa⟩:=program_correct cropAssignments s hp
  have hLen : cropAssignments.length=18 := by decide
  obtain ⟨tt,b,eb,hb,ct,h15,h16,_h0,_h2,copied,mb,ib,rb⟩:=
    cropProgram_correct L.beta (L.outputCount+gap L N) L.outputCount (gap L N)
      (core L N).output (finalBase L N) {a with pc:=0} rfl
        (NLAFFTClientBatchedCoreInputState.window_inputs_pc _ a (crop_inputs L N depth s hpadded hc) 0)
        (by omega) (crop_source_before L N)
  let t:=relocateState (program cropAssignments).length b
  have he:=execute_sequence (program cropAssignments) NLABatchedPolynomialWindowProgram.panelProgram
    s a b 18 tt (by simpa only [hLen] using ea) ha eb
  have ht : Halted cropEntry t := halted_sequence _ _ b hb
  have hCopy : ∀ row<L.beta,∀ k<L.outputCount,
      NLAPolynomialDegree.readComplex b.memory (finalBase L N) (row*L.outputCount+k)=
        NLAPolynomialDegree.readComplex s.memory (core L N).output
          (row*(L.outputCount+gap L N)+(gap L N+k)) := by
    simpa only [a,run_memory] using copied
  refine ⟨18+1+tt,t,he,ht,by omega,h15,h16,
    cropped_result L N initial s.memory b.memory hSource hCopy,?_,?_,?_⟩
  · intro z hz
    exact (mb z (Or.inl (lt_of_lt_of_le hz (buffer_before_final L N)))).trans
      ((congrFun (run_memory cropAssignments s) z).trans (hPrefix z hz))
  · intro i his
    exact (ib i (by omega)).trans (crop_high s i his)
  · intro i his
    exact (rb i his).trans (congrFun (run_reals cropAssignments s) i)

end NLAFFTClientBatchedCoreArbitraryCropEntry
