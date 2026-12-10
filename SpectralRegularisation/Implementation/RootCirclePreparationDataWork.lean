module

public import SpectralRegularisation.Implementation.RootCirclePreparationProgramWork

@[expose] public section

/-! Actual metadata and real-input setup for forward circle normalization.
The cache records only original inputs and addresses computed by earlier
instructions. No polynomial, inverse, power table or future trace is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLARootCirclePreparationData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootCirclePreparationProgram

def indexScratch : List ℕ := [32002,32003,32013,32014,32015,32018,32019,32020,32021,32022]

structure Cache (radix m source arena : ℕ) (s : MachineState) : Prop where
  degree : s.indices 32000=m
  original_source : s.indices 32018=source
  arena_base : s.indices 32003=arena
  count : s.indices 32020=m+1
  frontier : s.indices 32019=workspaceEnd radix m arena
  zero : s.indices 32013=0
  one : s.indices 32014=1
  two : s.indices 32015=2

theorem Cache.transfer {radix m source arena : ℕ} {s t : MachineState}
    (h : Cache radix m source arena s)
    (hi : ∀ i ∈ [32000,32018,32003,32020,32019,32013,32014,32015],t.indices i=s.indices i) :
    Cache radix m source arena t := by
  exact ⟨(hi _ (by simp)).trans h.degree,(hi _ (by simp)).trans h.original_source,
    (hi _ (by simp)).trans h.arena_base,(hi _ (by simp)).trans h.count,
    (hi _ (by simp)).trans h.frontier,(hi _ (by simp)).trans h.zero,
    (hi _ (by simp)).trans h.one,(hi _ (by simp)).trans h.two⟩

theorem copy_values (radix m source arena : ℕ) (s : MachineState)
    (hM : s.indices 32000=m) (hSource : s.indices 32002=source) (hArena : s.indices 32003=arena) :
    Cache radix m source arena (run (copyAssignments radix) s) ∧
      (run (copyAssignments radix) s).indices 0=m+1 ∧
      (run (copyAssignments radix) s).indices 1=m+1 ∧
      (run (copyAssignments radix) s).indices 16=source ∧
      (run (copyAssignments radix) s).indices 17=arena := by
  constructor
  · constructor <;> simp [copyAssignments,run,applyAssignment,value,destination,hM,hSource,hArena,
      workspaceEnd,Nat.mul_comm]
  · simp [copyAssignments,run,applyAssignment,value,destination,hM,hSource,hArena]

theorem assignments_cache_frame (radix : ℕ) (args : List Assignment)
    (hArgs : args=taylorAssignments ∨ args=scaleAssignments) (s : MachineState)
    (i : ℕ) (hi : 32000 ≤ i) (h22 : i≠32022) : (run args s).indices i=s.indices i := by
  apply run_index_outside
  rcases hArgs with rfl|rfl <;> simp [taylorAssignments,scaleAssignments,destination] <;> omega

theorem assignments_index_frame (radix : ℕ) (args : List Assignment)
    (hArgs : args=copyAssignments radix ∨ args=taylorAssignments ∨ args=scaleAssignments ∨ args=finishAssignments)
    (s : MachineState) (i : ℕ) (hi : 3610 ≤ i) (hOut : i∉indexScratch) :
    (run args s).indices i=s.indices i := by
  apply run_index_outside
  simp only [indexScratch,List.mem_cons,List.not_mem_nil,or_false] at hOut
  rcases hArgs with rfl|rfl|rfl|rfl <;>
    simp [copyAssignments,taylorAssignments,scaleAssignments,finishAssignments,destination] <;> omega

theorem taylor_values (radix m source arena : ℕ) (s : MachineState)
    (h : Cache radix m source arena s) :
    (run taylorAssignments s).indices 0=m+1 ∧ (run taylorAssignments s).indices 15=arena ∧
      (run taylorAssignments s).indices 17=arena+2*(m+1) ∧
      Cache radix m source arena (run taylorAssignments s) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [taylorAssignments,run,applyAssignment,value,destination,h.count,h.zero,h.two,h.arena_base]
  · simp [taylorAssignments,run,applyAssignment,value,destination,h.count,h.zero,h.two,h.arena_base]
  · simp [taylorAssignments,run,applyAssignment,value,destination,h.count,h.zero,h.two,h.arena_base,Nat.mul_comm]
  · apply h.transfer
    intro i hi
    apply assignments_cache_frame radix taylorAssignments (Or.inl rfl) s
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      omega

theorem scale_values (radix m source arena : ℕ) (s : MachineState)
    (h : Cache radix m source arena s) :
    (run scaleAssignments s).indices 0=m+1 ∧ (run scaleAssignments s).indices 15=arena ∧
      Cache radix m source arena (run scaleAssignments s) := by
  refine ⟨?_,?_,?_⟩
  · simp [scaleAssignments,run,applyAssignment,value,destination,h.count,h.zero,h.arena_base]
  · simp [scaleAssignments,run,applyAssignment,value,destination,h.count,h.zero,h.arena_base]
  · apply h.transfer
    intro i hi
    apply assignments_cache_frame radix scaleAssignments (Or.inr rfl) s
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      omega

theorem finish_values (radix m source arena : ℕ) (s : MachineState)
    (h : Cache radix m source arena s) :
    (run finishAssignments s).indices 32000=m ∧
      (run finishAssignments s).indices 32002=arena ∧
      (run finishAssignments s).indices 32003=workspaceEnd radix m arena ∧
      (run finishAssignments s).indices 0=m ∧
      (run finishAssignments s).indices 16=arena ∧
      (run finishAssignments s).indices 17=workspaceEnd radix m arena := by
  simp [finishAssignments,run,applyAssignment,value,destination,h.degree,h.arena_base,h.frontier,h.zero]

theorem centre_values (s : MachineState) :
    (centreResult s).registers 0=s.registers 6100 ∧
      (centreResult s).registers 1=s.registers 6101 := by
  simp [centreResult]

theorem powerInput_values (m : ℕ) (radius : ℝ) (s : MachineState)
    (hM : s.indices 32000=m) (hRadius : s.registers 6102=radius) :
    (powerInputResult s).registers 0=(m:ℝ) ∧
      (powerInputResult s).registers 5=radius⁻¹ ∧
      (powerInputResult s).registers 6103=radius⁻¹ := by
  simp [powerInputResult,hM,hRadius]

theorem scaleInput_values (s : MachineState) :
    (scaleInputResult s).registers 6104=s.registers 4 ∧
      (scaleInputResult s).registers 8=s.registers 4 ∧
      (scaleInputResult s).registers 9=s.registers 6102 := by
  simp [scaleInputResult]

theorem real_setup_frames (s t : MachineState)
    (ht : t=centreResult s ∨ t=powerInputResult s ∨ t=scaleInputResult s) :
    t.memory=s.memory ∧ t.indices=s.indices ∧
      (∀ i,6200 ≤ i → t.registers i=s.registers i) ∧
      (∀ i ∈ [6100,6101,6102],t.registers i=s.registers i) := by
  rcases ht with rfl|rfl|rfl <;> refine ⟨rfl,rfl,?_,?_⟩
  all_goals
    intro i hi
    simp only [centreResult,powerInputResult,scaleInputResult,Function.update_apply]
    split_ifs <;> simp_all <;> omega

end NLARootCirclePreparationData
end
