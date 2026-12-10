module

/- Attributed source port of BatchedCoreStoppedRootWork; original pinned source SHA256 53093147bd3d598c16cf8e1887272bfbeb111a1524300cba56eebdfc3cd9bb42. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedLoopWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedPreparationWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedRoot
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedProgram NLAFFTClientBatchedCoreStoppedCode
open NLAFFTClientBatchedCoreStoppedData NLAFFTClientBatchedCoreStoppedCache NLAFFTClientBatchedCoreStoppedRootStorage
open NLAFFTClientBatchedCoreStoppedSlotRead NLAFFTClientBatchedCoreStoppedLoop NLAFFTClientBatchedCoreLeafRepackAlgebra
variable {q R : ℕ}

def rootClock (K q R : ℕ) (L : Layout) (depth : ℕ) : ℕ :=
  33+tailClock K q R L depth 0 1 L.shift L.left L.right

theorem stoppedProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (v : RootStorage L) (depth : ℕ) (hDepth : L.halfPrecision=2^depth)
    (s : MachineState) (hp : s.pc=0) (hi : Inputs L s) :
    ∃ ticks t,execute (stoppedProgram K scheme) ticks s=some t ∧ Halted (stoppedProgram K scheme) t ∧
      t.pc=address K scheme 11 ∧ ticks ≤ rootClock K q R L depth ∧ RootCached L t ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L t.memory col.val k=
          NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L s.memory col.val k+
            (sourcePackedLeaf L s.memory col).coeff k) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      (∀ i,27000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨u,eu,pu,cu,mu,ru,iu⟩:=NLAFFTClientBatchedCoreStoppedPreparation.root_execute K scheme L s hp hi
  have cu' : Progress L 0 1 (2^depth) L.shift L.left L.right u := by
    rw [v.initial_channel,hDepth] at cu
    exact cu
  obtain ⟨tt,t,et,halt,pt,ct,ht,ut,mt,it,rt⟩:=tail_execute K scheme hK hq L v depth
    0 1 L.shift L.left L.right u pu cu' (by decide) (by simpa only [Nat.one_mul] using hDepth.symm)
      (by omega) (Or.inl ⟨rfl,rfl,rfl⟩)
  refine ⟨33+tt,t,?_,halt,pt,by dsimp only [rootClock];omega,ht,?_,?_,?_,?_⟩
  · rw [execute_add,eu,Option.bind_some]
    exact et
  · intro col k hk
    have hu:=ut col k hk
    rw [mu] at hu
    have hs : sourcePackedLeaf (currentLayout L 1 (2^depth) L.shift L.left L.right) s.memory col=
        sourcePackedLeaf L s.memory col := by
      unfold sourcePackedLeaf packedLeft packedRight
      dsimp only [currentLayout]
      rw [←hDepth,←v.initial_channel]
      rfl
    exact hu.trans (congrArg
      (fun z : ℂ => NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L s.memory col.val k+z)
        (congrArg (fun p : Polynomial ℂ => p.coeff k) hs))
  · intro z hz
    exact (mt z hz).trans (congrFun mu z)
  · intro i his
    exact (it i his).trans (iu i his)
  · intro i his
    exact (rt i his).trans (congrFun ru i)

end NLAFFTClientBatchedCoreStoppedRoot
