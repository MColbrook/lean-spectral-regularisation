module

public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeExecutionWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.FinalQ
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLAOrdinaryRectangularTransposeProgram NLAOrdinaryRectangularTransposeData
  NLAOrdinaryRectangularTransposeExecution NLAToomStridedGather

def qPort (left : Bool) : ℕ := if left then 178110 else 178240

def qRowMajorSetup (left : Bool) : List Assignment := [
  .literal 3204 0,.add 3200 180000 3204,.add 3201 180000 3204,.add 3202 (qPort left) 3204,
  .literal 3205 2,.mul 3206 180000 3205,.add 3203 31 3206,
  .mul 3207 180000 180000,.mul 3207 3207 3205,.add 31 3203 3207]
def publishQRowMajor : List Assignment := [.literal 7 0,.add 133020 180000 7,.add 133023 16 7]
def copyDenseQRowMajor (left : Bool) := sequenceProgram (program (qRowMajorSetup left))
  (sequenceProgram transposeProgram (program publishQRowMajor))

/-- Reuse the checked nonconjugating complex transpose. A column-major Q
is the row-major representation of its transpose, so this produces ordinary
row-major Q without changing any coefficient or conjugating it. -/
theorem dense_q_to_row_major (left : Bool) (a : MachineState) (pc : a.pc = 0) (n : ℕ)
    (count : a.indices 180000 = n) (live : a.indices (qPort left)+2*(n*n) ≤ a.indices 31) :
    ∃ ticks f, execute (copyDenseQRowMajor left) ticks a = some f ∧ Halted (copyDenseQRowMajor left) f ∧
      f.indices 133020 = n ∧ f.indices 133023 = a.indices 31+2*n ∧
      f.indices 31 = a.indices 31+2*n+2*(n*n) ∧
      (∀ i<n, ∀ j<n, complexWord f.memory (f.indices 133023) (i*n+j) =
        complexWord a.memory (a.indices (qPort left)) (j*n+i)) ∧
      (∀ x, x<a.indices 31 → f.memory x = a.memory x) ∧
      (∀ k, 3260 ≤ k → k ≠ 133020 → k ≠ 133023 → f.indices k = a.indices k) ∧
      (∀ k, 1 ≤ k → f.registers k = a.registers k) ∧ ticks ≤ 64*(n+1)^2 := by
  obtain ⟨first,halt,_⟩ := program_correct (qRowMajorSetup left) a pc
  let c := {run (qRowMajorSetup left) a with pc := 0}
  let output := a.indices 31+2*n
  have args : Inputs n n (a.indices (qPort left)) output c := by
    constructor <;> cases left <;> simp [c,run,qRowMajorSetup,qPort,applyAssignment,destination,value,count,output,Nat.mul_comm]
  have disjoint : Separated n n (a.indices (qPort left)) output := by
    right
    dsimp [output]
    nlinarith only [live]
  have old : c.memory = a.memory := run_memory _ _
  have top : c.indices 31 = output+2*(n*n) := by
    cases left <;> simp [c,run,qRowMajorSetup,qPort,applyAssignment,destination,value,count,output,Nat.mul_comm]
  have small : ∀ q ∈ qRowMajorSetup left, destination q < 3260 := by cases left <;> decide +kernel
  have setupKeep (k : ℕ) (large : 3260 ≤ k) : c.indices k = a.indices k := by
    change (run (qRowMajorSetup left) a).indices k = a.indices k
    apply run_index_outside (qRowMajorSetup left) a k
    intro q member equal
    have bound := small q member
    omega
  obtain ⟨t,g,second,stop,gpc,clock,rows,cols,out,endWord,words,mem,indices,reals⟩ :=
    transposeProgram_correct n n (a.indices (qPort left)) output disjoint c rfl args
  let g0 := {g with pc := 0}
  obtain ⟨third,last,_⟩ := program_correct publishQRowMajor g0 rfl
  let h := run publishQRowMajor g0
  have pointer : h.indices 133023 = output := by
    simp [h,g0,run,publishQRowMajor,applyAssignment,destination,value,out]
  have nword : h.indices 133020 = n := by
    have untouched : g.indices 180000 = n := (indices _ (by decide)).trans ((setupKeep _ (by decide)).trans count)
    simp [h,g0,run,publishQRowMajor,applyAssignment,destination,value,untouched]
  have keepsTop : programKeepsIndex transposeProgram 31 := by unfold programKeepsIndex; decide +kernel
  have heap : h.indices 31 = output+2*(n*n) := by
    have after : g.indices 31 = c.indices 31 := execute_keeps_index _ _ _ _ _ keepsTop second
    simpa [h,g0,run,publishQRowMajor,applyAssignment,destination,value] using after.trans top
  let inner := relocateState transposeProgram.length h
  have innerRun : execute (sequenceProgram transposeProgram (program publishQRowMajor)) (t+1+3) c = some inner :=
    execute_sequence _ _ _ _ _ t 3 second stop third
  have innerHalt : Halted (sequenceProgram transposeProgram (program publishQRowMajor)) inner := halted_sequence _ _ _ last
  let f := relocateState (program (qRowMajorSetup left)).length inner
  have totalRun : execute (copyDenseQRowMajor left) (10+1+(t+1+3)) a = some f := execute_sequence _ _ _ _ _ 10 _ first halt innerRun
  have finalMemory : f.memory = g.memory := by
    change (run publishQRowMajor g0).memory = g.memory
    exact run_memory publishQRowMajor g0
  have finalIndices : f.indices = h.indices := by simp [f,inner,relocateState]
  refine ⟨_,f,totalRun,halted_sequence _ _ _ innerHalt,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [finalIndices]; exact nword
  · rw [finalIndices]; exact pointer
  · rw [finalIndices]; exact heap
  · intro i hi j hj
    rw [finalMemory,show f.indices 133023=output from by rw [finalIndices]; exact pointer]
    simpa only [old,Nat.mul_comm] using words i hi j hj
  · intro x before
    rw [finalMemory]
    exact (mem x (Or.inl (by dsimp [output]; omega))).trans (congrFun old x)
  · intro k large nn np
    rw [finalIndices]
    have nz : k ≠ 7 := by omega
    have unchanged : h.indices k = g.indices k := by
      simp [h,g0,run,publishQRowMajor,applyAssignment,destination,value,
        Function.update_of_ne nn,Function.update_of_ne np,Function.update_of_ne nz]
    exact unchanged.trans ((indices k large).trans (setupKeep k large))
  · intro k large
    have equal : f.registers = g.registers := by
      change (run publishQRowMajor g0).registers = g.registers
      exact run_reals publishQRowMajor g0
    rw [equal]
    exact (reals k large).trans (congrFun (run_reals (qRowMajorSetup left) a) k)
  · dsimp [transposeClock] at clock
    nlinarith only [clock,Nat.zero_le n,Nat.zero_le (n^2)]

end NLARootBatch.FinalQ
end
