module

/- Attributed source port of BatchedCoreFirstKernelPreludeWork; original pinned source SHA256 a8a41fd3671cfcecd36554dc6204174c52180c4753a87e4eb9fd270b297c1a59. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreFirstKernelSelectionWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreFirstKernelPrelude
open NLAFFTClientBatchedCoreFirstKernelCode
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreTwoProductProgram NLAFFTClientBatchedCoreTwoProductData
open NLAFFTClientBatchedCoreTwoProductBuffers NLAFFTClientBatchedCoreFirstKernelPreparation
open NLAFFTClientBatchedCoreFirstKernelSelection
variable {q R : ℕ}

theorem prelude_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s)
    (hPrecision : 0<L.halfPrecision) :
    ∃ t, execute (firstKernelProgram K scheme) (3*chunks L+74) s=some t ∧
      t.pc=address K scheme 7 ∧ Ready L t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 18200 ≤ i → t.indices i=s.indices i) := by
  obtain ⟨s1,h1,p1,c1,m1,r1,i1⟩:=setup_execute K scheme L s hpc hi
  obtain ⟨s2,h2,p2,c2,g2,m2,r2,i2⟩:=cover_execute K scheme L s1 p1 c1 hPrecision
  obtain ⟨s3,h3,p3,c3,b3,m3,r3,i3⟩:=buffers_execute K scheme L s2 p2 c2 g2
  obtain ⟨t,h4,p4,c4,m4,r4,i4⟩:=choose_execute K scheme L s3 p3 c3 b3
  have he : execute (firstKernelProgram K scheme) (28+(3*chunks L+8)+24+14) s=some t := by
    rw [execute_add,execute_add,execute_add,h1,Option.bind_some,h2,Option.bind_some,h3,Option.bind_some]
    exact h4
  have hClock : 28+(3*chunks L+8)+24+14=3*chunks L+74 := by omega
  rw [hClock] at he
  refine ⟨t,he,p4,c4,m4.trans (m3.trans (m2.trans m1)),
    r4.trans (r3.trans (r2.trans r1)),?_⟩
  intro i hi
  exact (i4 i hi).trans ((i3 i hi).trans ((i2 i (by omega)).trans (i1 i hi)))

end NLAFFTClientBatchedCoreFirstKernelPrelude
