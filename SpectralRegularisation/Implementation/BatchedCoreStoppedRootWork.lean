module

public import SpectralRegularisation.Implementation.BatchedCoreStoppedLoopWork
public import SpectralRegularisation.Implementation.BatchedCoreStoppedPreparationWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreStoppedRoot
open DeterministicSpectralRegularisation
open NLABatchedCoreTwoProductData NLABatchedCoreStoppedProgram NLABatchedCoreStoppedCode
open NLABatchedCoreStoppedData NLABatchedCoreStoppedCache NLABatchedCoreStoppedRootStorage
open NLABatchedCoreStoppedSlotRead NLABatchedCoreStoppedLoop NLABatchedCoreLeafRepackAlgebra
variable {q R : ℕ}

def rootClock (K q R : ℕ) (L : Layout) (depth : ℕ) : ℕ :=
  33+tailClock K q R L depth 0 1 L.shift L.left L.right

theorem stoppedProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 2 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (v : RootStorage L) (depth : ℕ) (hDepth : L.halfPrecision=2^depth)
    (s : MachineState) (hp : s.pc=0) (hi : Inputs L s) :
    ∃ ticks t,execute (stoppedProgram K scheme) ticks s=some t ∧ Halted (stoppedProgram K scheme) t ∧
      t.pc=address K scheme 11 ∧ ticks ≤ rootClock K q R L depth ∧ RootCached L t ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLABatchedCoreRhsBatchLoopInvariant.outputValue L t.memory col.val k=
          NLABatchedCoreRhsBatchLoopInvariant.outputValue L s.memory col.val k+
            (sourcePackedLeaf L s.memory col).coeff k) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      (∀ i,27000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨u,eu,pu,cu,mu,ru,iu⟩:=NLABatchedCoreStoppedPreparation.root_execute K scheme L s hp hi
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
      (fun z : ℂ => NLABatchedCoreRhsBatchLoopInvariant.outputValue L s.memory col.val k+z)
        (congrArg (fun p : Polynomial ℂ => p.coeff k) hs))
  · intro z hz
    exact (mt z hz).trans (congrFun mu z)
  · intro i his
    exact (it i his).trans (iu i his)
  · intro i his
    exact (rt i his).trans (congrFun ru i)

end NLABatchedCoreStoppedRoot
