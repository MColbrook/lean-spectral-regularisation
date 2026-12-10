module

public import SpectralRegularisation.Implementation.BatchedCoreStoppedClosedRateWork
public import SpectralRegularisation.Implementation.BatchedCoreStoppedCallerWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreStoppedUniformExecution
open DeterministicSpectralRegularisation NLABatchedCoreTwoProductData
open NLABatchedCoreStoppedRootStorage NLABatchedCoreStoppedCache NLABatchedCoreLeafRepackAlgebra
open NLABatchedCoreStoppedClosedRate

/- A single rational matrix scheme and a single stopped program are chosen
before every runtime dimension, ordinary-word state, and caller. No trace
or cost bound is an input premise. The order is dyadic at this checkpoint. -/
theorem exists_uniform_caller :
    ∃ q R : ℕ,∃ scheme : NLAFixedRankMatrix.Scheme q R,∃ omega C : ℝ,
      2 ≤ q ∧ 2<omega ∧ omega<(119/50:ℝ) ∧ 0<C ∧
      ∀ (before after : Program) (stop : Instruction) (L : Layout) (v : RootStorage L)
        (depth : ℕ),L.halfPrecision=2^depth → L.weightCount ≤ L.halfPrecision →
        ∀ (s : MachineState),s.pc=before.length → Inputs L s →
        ∃ ticks t,execute (embedProgram before
          (NLABatchedCoreStoppedProgram.stoppedProgram (2^16) scheme) after stop) ticks s=some t ∧
          (embedProgram before (NLABatchedCoreStoppedProgram.stoppedProgram (2^16) scheme)
            after stop)[t.pc]?=some stop ∧
          t.pc=before.length+NLABatchedCoreStoppedProgram.address (2^16) scheme 11 ∧
          (ticks:ℝ) ≤ C*closedEnvelope L omega ∧ RootCached L t ∧
          (∀ col : Fin L.beta,∀ k<L.outputCount,
            NLABatchedCoreRhsBatchLoopInvariant.outputValue L t.memory col.val k=
              NLABatchedCoreRhsBatchLoopInvariant.outputValue L s.memory col.val k+
                (sourcePackedLeaf L s.memory col).coeff k) ∧
          (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
          (∀ i,27000 ≤ i → t.indices i=s.indices i) ∧
          (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨q,R,scheme,hq,_hRank,omega,C,ho,hu,hC,hClock⟩:=exists_fixed_root_clock
  refine ⟨q,R,scheme,omega,C,hq,ho,hu,hC,?_⟩
  intro before after stop L v depth hDepth hw s hp hi
  obtain ⟨ticks,t,et,halt,pc,ct,cache,ut,mt,it,rt⟩:=
    NLABatchedCoreStoppedCaller.stoppedProgram_in_caller before after stop (2^16) scheme
      (by decide) hq L v depth hDepth s hp hi
  have hc:=hClock L depth hDepth v.cutoff_fits hw
  have ht : (ticks:ℝ) ≤ NLABatchedCoreStoppedRoot.rootClock (2^16) q R L depth :=
    (Nat.cast_le (α := ℝ)).mpr ct
  exact ⟨ticks,t,et,halt,pc,ht.trans hc,cache,ut,mt,it,rt⟩

end NLABatchedCoreStoppedUniformExecution
