module

public import SpectralRegularisation.Implementation.BatchedCoreStoppedAllocationProgramWork
public import SpectralRegularisation.Implementation.BatchedCoreStoppedCallerWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreStoppedAllocatedExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedCoreTwoProductData NLABatchedCoreStoppedRootStorage NLABatchedCoreStoppedAllocationData
open NLABatchedCoreStoppedAllocationProgram NLABatchedCoreStoppedRoot NLABatchedCoreStoppedCache
open NLABatchedCoreLeafRepackAlgebra
variable {q R : ℕ}

def allocatedProgram (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  embedProgram (code allocationAssignments 0) (NLABatchedCoreStoppedProgram.stoppedProgram K scheme) [] .halt

theorem allocatedProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 2 ≤ K) (hq : 2 ≤ q) (L : Layout) (depth : ℕ) (hDepth : L.halfPrecision=2^depth)
    (s : MachineState) (hp : s.pc=0) (hi : Inputs L s) (ha : L.alpha ≤ L.halfPrecision)
    (hU : L.weights+2*(L.alpha*L.weightCount) ≤ L.buffer)
    (hV : L.left+2*(L.alpha*L.halfPrecision) ≤ L.buffer)
    (hW : L.right+2*(L.beta*L.halfPrecision) ≤ L.buffer) :
    ∃ ticks t,execute (allocatedProgram K scheme) ticks s=some t ∧ Halted (allocatedProgram K scheme) t ∧
      ticks ≤ 30+rootClock K q R (allocated L) depth ∧ RootCached (allocated L) t ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLABatchedCoreRhsBatchLoopInvariant.outputValue (allocated L) t.memory col.val k=
          NLABatchedCoreRhsBatchLoopInvariant.outputValue (allocated L) s.memory col.val k+
            (sourcePackedLeaf (allocated L) s.memory col).coeff k) ∧
      (∀ z,z<fresh L → t.memory z=s.memory z) ∧
      (∀ i,27000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let before:=code allocationAssignments 0
  let a:=run allocationAssignments s
  have hLength : before.length=30 := by simp only [before,code_length,allocationAssignments_length]
  have ea : execute (allocatedProgram K scheme) 30 s=some a := by
    have he:=code_execute allocationAssignments []
      ((NLABatchedCoreStoppedProgram.stoppedProgram K scheme).map (relocateInstruction before.length .halt)) s hp
    simpa only [allocatedProgram,embedProgram,List.nil_append,List.append_nil,List.length_nil,hLength,
      code_length,allocationAssignments_length,a] using he
  have pa : a.pc=before.length := by
    rw [hLength]
    simpa only [a,allocationAssignments_length] using (program_correct allocationAssignments s hp).2.2
  have hN : 0<L.halfPrecision := by rw [hDepth];positivity
  have va:=allocated_storage L hN ha hU hV hW
  obtain ⟨tr,t,er,halt,pt,ct,ht,ut,mt,it,rt⟩:=NLABatchedCoreStoppedCaller.stoppedProgram_in_caller
    before [] .halt K scheme hK hq (allocated L) va depth hDepth a pa (allocation_values L s hi)
  refine ⟨30+tr,t,?_,halt,by omega,ht,?_,?_,?_,?_⟩
  · rw [execute_add,ea,Option.bind_some]
    exact er
  · intro col k hk
    have hu:=ut col k hk
    simpa only [a,run_memory] using hu
  · intro z hz
    exact (mt z hz).trans (congrFun (run_memory allocationAssignments s) z)
  · intro i his
    exact (it i his).trans (allocation_high s i his)
  · intro i his
    exact (rt i his).trans (congrFun (run_reals allocationAssignments s) i)

end NLABatchedCoreStoppedAllocatedExecution
