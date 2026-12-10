module

public import SpectralRegularisation.Implementation.RootRescaledCopyWork
public import SpectralRegularisation.Implementation.ComplexConstantFillWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Fixed metadata/control for merging returned child root arrays. The inner
kernel is a STATIC program parameter, specialized to actual rescaled-copy or
constant-fill code. The outer kernel is always the checked rescaled copy.
No runtime code, root table, scratch preparation or trace is an opcode. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFactorMerge
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAPolynomialDegree

def setupAssignments : List Assignment := [
  .literal 33514 0,.add 33522 20 33514,.add 33523 32009 33514,.add 33524 19 33514,
  .sub 33525 33300 32009,.literal 33526 2,
  .mul 33527 33523 33526,.add 33527 33522 33527,
  .mul 33528 33300 33526,.add 33528 33522 33528,
  .add 0 33523 33514,.add 15 33520 33514,.add 16 33522 33514]

def centreProgram : Program := [.copy 8 6000 1,.copy 9 6001 2,.halt]

def centred (s : MachineState) : MachineState :=
  {s with pc:=2,registers:=Function.update (Function.update s.registers 8 (s.registers 6000)) 9 (s.registers 6001)}

def firstInput (s : MachineState) : MachineState :=
  {centred {run setupAssignments {s with pc:=0} with pc:=0} with pc:=0}

def outerAssignments : List Assignment := [
  .add 0 33525 33514,.add 15 33524 33514,.add 16 33527 33514]

def finishAssignments : List Assignment := [
  .add 18 33300 33514,.add 19 33522 33514,.add 20 33528 33514,
  .add 17 33528 33514,.add 5 33304 33514,.add 33000 33305 33514]

def mergeSources (first : Program) : List Program := [program setupAssignments,centreProgram,
  first,program outerAssignments,NLARootRescaledCopy.rescaleProgram,program finishAssignments]

def mergeSize (first : Program) : ℕ := first.length+73

def mergeProgram (first : Program) : Program := chainCode (mergeSources first) 0 (mergeSize first)++[.halt]

theorem merge_source_size (first : Program) : ((mergeSources first).map List.length).sum=mergeSize first := by
  simp [mergeSources,mergeSize,program_length,setupAssignments,centreProgram,outerAssignments,
    finishAssignments,NLARootRescaledCopy.rescale_length]
  omega

theorem merge_length (first : Program) : (mergeProgram first).length=first.length+74 := by
  rw [mergeProgram,List.length_append,chainCode_length,merge_source_size]
  simp [mergeSize]

theorem merge_halted (first : Program) (s : MachineState) (hpc : s.pc=mergeSize first) :
    Halted (mergeProgram first) s := by
  have h:=instruction_at_prefix (chainCode (mergeSources first) 0 (mergeSize first)) [] .halt
  rw [chainCode_length,merge_source_size] at h
  simpa only [Halted,mergeProgram,hpc] using h

theorem centre_execute (s : MachineState) (hpc : s.pc=0) :
    execute centreProgram 2 s=some (centred s) ∧ Halted centreProgram (centred s) := by
  constructor
  · simp [execute,step,centreProgram,centred,hpc]
  · rfl

structure Cache (m k outer out top phase : ℕ) (s : MachineState) : Prop where
  zero : s.indices 33514=0
  degree : s.indices 33300=m
  saved_top : s.indices 33304=top
  saved_phase : s.indices 33305=phase
  output : s.indices 33522=out
  inner_count : s.indices 33523=k
  outer_source : s.indices 33524=outer
  outer_count : s.indices 33525=m-k
  outer_target : s.indices 33527=out+2*k
  frontier : s.indices 33528=out+2*m

theorem Cache.transfer {m k outer out top phase : ℕ} {s t : MachineState}
    (h : Cache m k outer out top phase s)
    (hKeep : ∀ i,20 ≤ i → i∉[33500,33501,33502,33503] → t.indices i=s.indices i) :
    Cache m k outer out top phase t := by
  exact ⟨(hKeep _ (by decide) (by decide)).trans h.zero,
    (hKeep _ (by decide) (by decide)).trans h.degree,
    (hKeep _ (by decide) (by decide)).trans h.saved_top,
    (hKeep _ (by decide) (by decide)).trans h.saved_phase,
    (hKeep _ (by decide) (by decide)).trans h.output,
    (hKeep _ (by decide) (by decide)).trans h.inner_count,
    (hKeep _ (by decide) (by decide)).trans h.outer_source,
    (hKeep _ (by decide) (by decide)).trans h.outer_count,
    (hKeep _ (by decide) (by decide)).trans h.outer_target,
    (hKeep _ (by decide) (by decide)).trans h.frontier⟩

theorem setup_cache (m k outer out top phase : ℕ) (s : MachineState)
    (hM : s.indices 33300=m) (hK : s.indices 32009=k) (hOuter : s.indices 19=outer)
    (hOut : s.indices 20=out) (hTop : s.indices 33304=top) (hPhase : s.indices 33305=phase) :
    Cache m k outer out top phase (firstInput s) := by
  constructor <;>
    simp [firstInput,centred,setupAssignments,run,applyAssignment,value,destination,
      hM,hK,hOuter,hOut,hTop,hPhase,Nat.mul_comm]

theorem firstInput_values (s : MachineState) :
    (firstInput s).indices 0=s.indices 32009 ∧ (firstInput s).indices 15=s.indices 33520 ∧
      (firstInput s).indices 16=s.indices 20 ∧
      (firstInput s).registers 8=s.registers 6000 ∧ (firstInput s).registers 9=s.registers 6001 ∧
      (firstInput s).memory=s.memory := by
  simp [firstInput,centred,setupAssignments,run,applyAssignment,value,destination]

theorem assignment_high_frame (args : List Assignment)
    (hArgs : args=setupAssignments ∨ args=outerAssignments ∨ args=finishAssignments)
    (s : MachineState) (i : ℕ) (hi : 40000 ≤ i) : (run args s).indices i=s.indices i := by
  apply run_index_outside
  rcases hArgs with rfl|rfl|rfl <;> simp [setupAssignments,outerAssignments,finishAssignments,destination] <;> omega

theorem outer_high_frame (s : MachineState) (i : ℕ) (hi : 20 ≤ i) :
    (run outerAssignments s).indices i=s.indices i := by
  apply run_index_outside
  simp [outerAssignments,destination]
  omega

theorem outer_values (m k outer out top phase : ℕ) (s : MachineState)
    (h : Cache m k outer out top phase s) :
    (run outerAssignments s).indices 0=m-k ∧ (run outerAssignments s).indices 15=outer ∧
      (run outerAssignments s).indices 16=out+2*k := by
  simp [outerAssignments,run,applyAssignment,value,destination,h.zero,h.outer_count,h.outer_source,h.outer_target]

theorem finish_values (m k outer out top phase : ℕ) (s : MachineState)
    (h : Cache m k outer out top phase s) :
    (run finishAssignments s).indices 18=m ∧ (run finishAssignments s).indices 19=out ∧
      (run finishAssignments s).indices 20=out+2*m ∧ (run finishAssignments s).indices 17=out+2*m ∧
      (run finishAssignments s).indices 5=top ∧ (run finishAssignments s).indices 33000=phase := by
  simp [finishAssignments,run,applyAssignment,value,destination,h.zero,h.degree,h.output,
    h.frontier,h.saved_top,h.saved_phase]

theorem readComplex_before (memory old : ℕ→ℝ) (source n bound : ℕ)
    (hSource : source+2*n ≤ bound) (hMem : ∀ x,x<bound → memory x=old x)
    (j : ℕ) (hj : j<n) : readComplex memory source j=readComplex old source j := by
  apply Complex.ext
  · exact hMem _ (by omega)
  · exact hMem _ (by omega)

structure InnerResult (k out : ℕ) (words : ℕ→ℂ) (initial final : MachineState) : Prop where
  values : ∀ j<k,readComplex final.memory out j=words j
  memory_frame : ∀ x,x<out ∨ out+2*k ≤ x → final.memory x=initial.memory x
  index_frame : ∀ i,20 ≤ i → i∉[33500,33501,33502,33503] → final.indices i=initial.indices i
  real_frame : ∀ i,10 ≤ i → final.registers i=initial.registers i

end NLARootFactorMerge
end
