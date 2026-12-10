module

/- Attributed source port of BatchedCoreLeafSourceExecutionWork; original pinned source SHA256 79cd041c0a489b145d4ccb3ac9b9936e45bf971c014b73cc4ec278b17da5921e. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafCallerWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafSourceAlgebraWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafSourceExecution
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreTwoProductProgram NLAFFTClientBatchedCoreTwoProductData
open NLAFFTClientBatchedCoreTwoProductBuffers NLAFFTClientBatchedCoreTwoProductArguments
open NLAFFTClientBatchedCoreTwoProductExecution NLAFFTClientBatchedCoreLeafExecution NLAFFTClientBatchedCoreLeafSourceAlgebra
variable {q R : ℕ}

theorem leafProgram_source_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (hMode : L.mode≠0)
    (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) (v : Valid L)
    (hOutArena : L.output+2*(L.beta*L.outputCount) ≤ L.arena) :
    ∃ ticks t,execute (twoProductProgram K scheme) ticks s=some t ∧ Halted (twoProductProgram K scheme) t ∧
      t.pc=address K scheme 20 ∧ Ready L t ∧ ticks ≤ executionClock K q R L ∧ t.indices 17=bufferEnd L ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLAFFTClientBatchedPolynomialJoinGeometry.outputValue (joinLayout L) t.memory col.val k=
          NLAFFTClientBatchedPolynomialJoinGeometry.outputValue (joinLayout L) s.memory col.val k+
            (sourceLeaf L s.memory col).coeff k) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      NLAFFTClientBatchedCoreTwoProductFrame.MemoryFrame K q R L s.memory t.memory ∧
      (∀ i,18200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,he,hh,hp,hr,ht,ho,hu,hm,hf,hi',hx⟩:=
    leafProgram_correct K scheme hK hq L hMode s hpc hi v hOutArena
  refine ⟨ticks,t,he,hh,hp,hr,ht,ho,?_,hm,hf,hi',hx⟩
  intro col k hk
  have h:=hu col.val col.isLt k hk
  rwa [canonicalLeaf_eq_sourceLeaf L s.memory hMode col] at h

theorem leafProgram_source_in_caller (before after : Program) (stop : Instruction)
    (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (hMode : L.mode≠0) (s : MachineState) (hpc : s.pc=before.length)
    (hi : Inputs L s) (v : Valid L)
    (hOutArena : L.output+2*(L.beta*L.outputCount) ≤ L.arena) :
    ∃ ticks t,execute (embedProgram before (twoProductProgram K scheme) after stop) ticks s=some t ∧
      (embedProgram before (twoProductProgram K scheme) after stop)[t.pc]?=some stop ∧
      t.pc=before.length+address K scheme 20 ∧ Ready L t ∧ ticks ≤ executionClock K q R L ∧
      t.indices 17=bufferEnd L ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLAFFTClientBatchedPolynomialJoinGeometry.outputValue (joinLayout L) t.memory col.val k=
          NLAFFTClientBatchedPolynomialJoinGeometry.outputValue (joinLayout L) s.memory col.val k+
            (sourceLeaf L s.memory col).coeff k) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      NLAFFTClientBatchedCoreTwoProductFrame.MemoryFrame K q R L s.memory t.memory ∧
      (∀ i,18200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,he,hh,hp,hr,ht,ho,hu,hm,hf,hi',hx⟩:=
    NLAFFTClientBatchedCoreLeafCaller.leafProgram_in_caller before after stop K scheme hK hq L hMode s hpc hi v hOutArena
  refine ⟨ticks,t,he,hh,hp,hr,ht,ho,?_,hm,hf,hi',hx⟩
  intro col k hk
  have h:=hu col.val col.isLt k hk
  rwa [canonicalLeaf_eq_sourceLeaf L s.memory hMode col] at h

end NLAFFTClientBatchedCoreLeafSourceExecution
