module

public import SpectralRegularisation.Implementation.BatchedCoreStoppedLeafCallWork
public import SpectralRegularisation.Implementation.BatchedCoreStoppedRootLeafWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreStoppedFinish
open DeterministicSpectralRegularisation
open NLABatchedCoreTwoProductData NLABatchedCoreStoppedProgram NLABatchedCoreStoppedCode
open NLABatchedCoreStoppedData NLABatchedCoreStoppedCache NLABatchedCoreStoppedControl
open NLABatchedCoreStoppedControlFrames NLABatchedCoreStoppedRootStorage NLABatchedCoreStoppedSlotRead
open NLABatchedCoreStoppedRootLeaf NLABatchedCoreLeafRepackAlgebra
variable {q R : ℕ}

theorem finish_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 2 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (v : RootStorage L) (level g N shift vs ws : ℕ)
    (s : MachineState) (hp : s.pc=address K scheme 1)
    (hc : Progress L level g N shift vs ws s) (hg : 0<g) (hN : 0<N)
    (hm : g*N=L.halfPrecision) (hl : level+1 ≤ L.halfPrecision+2)
    (hs : SourcePositions L level vs ws) (hStop : ¬2*g<L.alpha) :
    ∃ ticks t,execute (stoppedProgram K scheme) ticks s=some t ∧ Halted (stoppedProgram K scheme) t ∧
      t.pc=address K scheme 11 ∧
      ticks ≤ NLABatchedCorePackedLeafData.closedClock K q R (currentLayout L g N shift vs ws)+19 ∧
      RootCached L t ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLABatchedCoreRhsBatchLoopInvariant.outputValue L t.memory col.val k=
          NLABatchedCoreRhsBatchLoopInvariant.outputValue L s.memory col.val k+
            (sourcePackedLeaf (currentLayout L g N shift vs ws) s.memory col).coeff k) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      (∀ i,27000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let u:=guardedState K scheme s
  have eu : execute (stoppedProgram K scheme) 2 s=some u :=guard_execute K scheme s hp
  have pu : u.pc=address K scheme 9 := by
    simp [u,guardedState,hc.channels_eq,hc.root.alpha_eq,hStop]
  have cu : Progress L level g N shift vs ws u :=guard_progress K scheme L level g N shift vs ws s hc
  have vl:=leaf_valid_from_root L v level g N shift vs ws hg hN hm
  obtain ⟨hV,hW⟩:=source_spans_from_root L v level g N vs ws hm hl hs
  have hU: L.weights+2*(L.alpha*L.weightCount) ≤ commonBuffer L :=
    (original_sources_before L v).1.trans (buffer_before_common L)
  obtain ⟨tl,t,el,halt,pt,cl,ct,ut,mt,ft,it,rt⟩:=NLABatchedCoreStoppedLeafCall.leaf_call
    K scheme hK hq L level g N shift vs ws u pu cu vl hV hW hU
  refine ⟨2+tl,t,?_,halt,pt,by omega,ct.root,ut,?_,?_,rt⟩
  · rw [execute_add,eu,Option.bind_some]
    exact el
  · intro z hz
    exact mt z (lt_of_lt_of_le hz (buffer_before_common L))
  · intro i his
    have he : u.indices i=s.indices i := by simp [u,guardedState,show i≠26026 by omega]
    exact (it i his).trans he

end NLABatchedCoreStoppedFinish
