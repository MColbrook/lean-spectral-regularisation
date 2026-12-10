module

public import SpectralRegularisation.Implementation.RootRecursiveRealFrameWork
public import SpectralRegularisation.Implementation.UniformMatrixSchedulerWork

@[expose] public section

/-! Fixed ordinary return code for a derivative child. The three child result
indices are copied before the natural-word pop overwrites the compact frame.
The parent is restored from actual memory, and the outer-query arena is
computed with natural addition/multiplication. No bound, pointer or return
history is supplied by a root oracle. The child execution remains separate.
Attribution: NaturalIndexCode, NaturalStackFrames and UniformMatrixScheduler
provide the checked assignment, word decoder and finite sequence compiler. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDerivativeReturnProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootRecursiveFrames NLAUniformMatrixScheduler

def rememberAssignments : List Assignment := [
  .literal 33310 0,.add 33200 18 33310,.add 33201 19 33310,.add 33202 20 33310]

def rebuildAssignments : List Assignment := [
  .add 33300 8 33310,.add 33301 9 33310,.add 33302 10 33310,
  .add 33303 11 33310,.add 33304 12 33310,.add 33305 13 33310,
  .add 33309 14 33310,.add 33311 15 33310,.add 33306 16 33310,
  .add 33307 17 33310,.add 33308 18 33310,
  .add 0 33300 33310,.add 4500 33301 33310,.add 15 33302 33310,
  .add 197 33309 33310,.add 5 33304 33310,.add 33000 33305 33310,
  .add 18 33200 33310,.add 19 33201 33310,.add 20 33202 33310,
  .literal 33203 1,.literal 33204 4,.add 33205 18 33203,
  .mul 33205 33205 18,.mul 33205 33205 33204,.add 17 20 33205]

def returnSources : List Program := [program rememberAssignments,
  restorePrecisionProgram,NLANaturalStackFrames.popProgram 16,program rebuildAssignments]

def returnSize : ℕ := 381

def returnProgram : Program := chainCode returnSources 0 returnSize++[.halt]

theorem assignments_lengths : rememberAssignments.length=4 ∧ rebuildAssignments.length=26 := by decide

theorem return_source_size : (returnSources.map List.length).sum=381 := by
  simp [returnSources,program_length,rememberAssignments,rebuildAssignments,
    precisionProgram_lengths.2,NLANaturalStackFrames.popProgram_length]

theorem return_length : returnProgram.length=382 := by
  rw [returnProgram,List.length_append,chainCode_length,return_source_size]
  rfl

theorem return_halted (s : MachineState) (hpc : s.pc=returnSize) : Halted returnProgram s := by
  have h:=instruction_at_prefix (chainCode returnSources 0 returnSize) [] .halt
  rw [chainCode_length,return_source_size] at h
  simpa only [Halted,returnProgram,hpc,returnSize] using h

theorem return_trace_executes (initial output : MachineState) (ticks : ℕ)
    (h : ChainExecution returnSources initial ticks output) :
    execute returnProgram ticks {initial with pc:=0}=some {output with pc:=returnSize} := by
  have he:=chainExecution_compile h [] [.halt] returnSize
  simpa [returnProgram,returnSources] using he

theorem remember_values (s : MachineState) :
    (run rememberAssignments s).indices 33200=s.indices 18 ∧
      (run rememberAssignments s).indices 33201=s.indices 19 ∧
      (run rememberAssignments s).indices 33202=s.indices 20 ∧
      (run rememberAssignments s).indices 33310=0 := by
  simp [rememberAssignments,run,applyAssignment,value,destination]

theorem remember_top (s : MachineState) : (run rememberAssignments s).indices 5=s.indices 5 := by
  simp [rememberAssignments,run,applyAssignment,value,destination]

theorem rebuild_values (m b source arena top phase B d childSource childArena request roots frontier : ℕ)
    (s : MachineState)
    (hSlots : ∀ i < 16,s.indices (8+i)=
      (savedWords m b source arena top phase B d childSource childArena request).getD i 0)
    (hD : s.indices 33200=d) (hRoots : s.indices 33201=roots)
    (hFront : s.indices 33202=frontier) (hZero : s.indices 33310=0) :
    ParentCache m b source arena top phase (run rebuildAssignments s) ∧
      (run rebuildAssignments s).indices 0=m ∧
      (run rebuildAssignments s).indices 4500=b ∧
      (run rebuildAssignments s).indices 15=source ∧
      (run rebuildAssignments s).indices 197=B ∧
      (run rebuildAssignments s).indices 5=top ∧
      (run rebuildAssignments s).indices 33000=phase ∧
      (run rebuildAssignments s).indices 18=d ∧
      (run rebuildAssignments s).indices 19=roots ∧
      (run rebuildAssignments s).indices 20=frontier ∧
      (run rebuildAssignments s).indices 17=frontier+4*d*(d+1) := by
  have h0 : s.indices 8=m := by simpa [savedWords] using hSlots 0 (by decide)
  have h1 : s.indices 9=b := by simpa [savedWords] using hSlots 1 (by decide)
  have h2 : s.indices 10=source := by simpa [savedWords] using hSlots 2 (by decide)
  have h3 : s.indices 11=arena := by simpa [savedWords] using hSlots 3 (by decide)
  have h4 : s.indices 12=top := by simpa [savedWords] using hSlots 4 (by decide)
  have h5 : s.indices 13=phase := by simpa [savedWords] using hSlots 5 (by decide)
  have h6 : s.indices 14=B := by simpa [savedWords] using hSlots 6 (by decide)
  simp [ParentCache,rebuildAssignments,run,applyAssignment,value,destination,
    h0,h1,h2,h3,h4,h5,h6,hD,hRoots,hFront,hZero,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem assignments_high_frame (args : List Assignment)
    (hArgs : args=rememberAssignments ∨ args=rebuildAssignments)
    (s : MachineState) (i : ℕ) (hi : 40000 ≤ i) : (run args s).indices i=s.indices i := by
  apply run_index_outside
  rcases hArgs with rfl|rfl <;> simp [rememberAssignments,rebuildAssignments,destination] <;> omega

end NLARootDerivativeReturnProgram
end
