module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Charged metadata preparations for the actual median/annulus/filter loop.
The initial candidate count/source/frontier are ordinary natural registers
18/19/20. All persistent words are cached before a query may reuse its ABI.
No label, root, trace or logarithm is an executed instruction. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusOuterPreparation
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 30004 0,.literal 30005 1,
  .add 30000 0 30004,.add 30001 15 30004,.add 30002 17 30004,
  .add 30003 197 30004,.add 30006 18 30004,.add 30010 18 30004,
  .add 30011 19 30004,.add 30012 20 30004,.add 105 18 30004]

def budgetAssignments : List Assignment := [
  .add 30014 100 30005,.add 30015 30014 30004]

def candidateAssignments : List Assignment := [
  .add 0 30010 30004,.add 15 30011 30004]

def saveArenaAssignments : List Assignment := [.add 30013 16 30004]

def filterAssignments : List Assignment := [
  .add 0 30010 30004,.add 15 30011 30004,.add 16 30013 30004]

def advanceAssignments : List Assignment := [
  .add 30010 0 30004,.add 30011 15 30004,.sub 30014 30014 30005]

def queryArgsProgram : Program := [
  .indexAdd 0 30000 30004 1,.indexAdd 15 30001 30004 2,
  .indexAdd 17 30002 30004 3,.indexAdd 197 30003 30004 4,
  .copy 0 8 5,.copy 1 9 6,.halt]

def queryArgsState (s : MachineState) : MachineState :=
  let ix:=Function.update s.indices 0 (s.indices 30000+s.indices 30004)
  let ix:=Function.update ix 15 (s.indices 30001+s.indices 30004)
  let ix:=Function.update ix 17 (s.indices 30002+s.indices 30004)
  let ix:=Function.update ix 197 (s.indices 30003+s.indices 30004)
  {s with pc:=6,indices:=ix,registers:=Function.update (Function.update s.registers 0 (s.registers 8)) 1 (s.registers 9)}

theorem assignment_lengths :
    setupAssignments.length=11 ∧ budgetAssignments.length=2 ∧
    candidateAssignments.length=2 ∧ saveArenaAssignments.length=1 ∧
    filterAssignments.length=3 ∧ advanceAssignments.length=3 := by decide

theorem setup_values (s : MachineState) :
    (run setupAssignments s).indices 30004=0 ∧
    (run setupAssignments s).indices 30005=1 ∧
    (run setupAssignments s).indices 30000=s.indices 0 ∧
    (run setupAssignments s).indices 30001=s.indices 15 ∧
    (run setupAssignments s).indices 30002=s.indices 17 ∧
    (run setupAssignments s).indices 30003=s.indices 197 ∧
    (run setupAssignments s).indices 30006=s.indices 18 ∧
    (run setupAssignments s).indices 30010=s.indices 18 ∧
    (run setupAssignments s).indices 30011=s.indices 19 ∧
    (run setupAssignments s).indices 30012=s.indices 20 ∧
    (run setupAssignments s).indices 105=s.indices 18 := by
  simp [setupAssignments,run,applyAssignment,destination,value]

theorem setup_index_frame (s : MachineState) (i : ℕ)
    (h : i ∉ [30004,30005,30000,30001,30002,30003,30006,30010,30011,30012,105]) :
    (run setupAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [setupAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp_all [destination]

theorem budget_values (s : MachineState) (hZero : s.indices 30004=0)
    (hOne : s.indices 30005=1) :
    (run budgetAssignments s).indices 30014=s.indices 100+1 ∧
    (run budgetAssignments s).indices 30015=s.indices 100+1 := by
  simp [budgetAssignments,run,applyAssignment,destination,value,hZero,hOne]

theorem candidate_values (s : MachineState) (hZero : s.indices 30004=0) :
    (run candidateAssignments s).indices 0=s.indices 30010 ∧
    (run candidateAssignments s).indices 15=s.indices 30011 := by
  simp [candidateAssignments,run,applyAssignment,destination,value,hZero]

theorem saveArena_value (s : MachineState) (hZero : s.indices 30004=0) :
    (run saveArenaAssignments s).indices 30013=s.indices 16 := by
  simp [saveArenaAssignments,run,applyAssignment,destination,value,hZero]

theorem filter_values (s : MachineState) (hZero : s.indices 30004=0) :
    (run filterAssignments s).indices 0=s.indices 30010 ∧
    (run filterAssignments s).indices 15=s.indices 30011 ∧
    (run filterAssignments s).indices 16=s.indices 30013 := by
  simp [filterAssignments,run,applyAssignment,destination,value,hZero]

theorem advance_values (s : MachineState) (hZero : s.indices 30004=0)
    (hOne : s.indices 30005=1) :
    (run advanceAssignments s).indices 30010=s.indices 0 ∧
    (run advanceAssignments s).indices 30011=s.indices 15 ∧
    (run advanceAssignments s).indices 30014=s.indices 30014-1 := by
  simp [advanceAssignments,run,applyAssignment,destination,value,hZero,hOne]

theorem preparations_high_frame (as : List Assignment)
    (ha : as=budgetAssignments ∨ as=candidateAssignments ∨ as=saveArenaAssignments ∨
      as=filterAssignments ∨ as=advanceAssignments) (s : MachineState) (i : ℕ)
    (hi : 30016 ≤ i) : (run as s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha'
  have hDest : ∀ b ∈ as,destination b < 30016 := by
    rcases ha with rfl|rfl|rfl|rfl|rfl <;>
      simp [budgetAssignments,candidateAssignments,saveArenaAssignments,
        filterAssignments,advanceAssignments,destination]
  have hb:=hDest a ha'
  omega

theorem queryArgsProgram_length : queryArgsProgram.length=7 := by decide

theorem queryArgs_execute (s : MachineState) (hpc : s.pc=0) :
    execute queryArgsProgram 6 s=some (queryArgsState s) := by
  simp [execute,step,queryArgsProgram,queryArgsState,hpc]

theorem queryArgs_correct (s : MachineState) (hpc : s.pc=0) (hZero : s.indices 30004=0) :
    ∃ final,execute queryArgsProgram 6 s=some final ∧ Halted queryArgsProgram final ∧
      final.pc=6 ∧ final.indices 0=s.indices 30000 ∧
      final.indices 15=s.indices 30001 ∧ final.indices 17=s.indices 30002 ∧
      final.indices 197=s.indices 30003 ∧
      (⟨final.registers 0,final.registers 1⟩ : ℂ)=(⟨s.registers 8,s.registers 9⟩ : ℂ) ∧
      final.memory=s.memory ∧
      (∀ i,i≠0 → i≠15 → i≠17 → i≠197 → final.indices i=s.indices i) ∧
      (∀ i,i≠0 → i≠1 → final.registers i=s.registers i) := by
  refine ⟨queryArgsState s,queryArgs_execute s hpc,?_,rfl,?_,?_,?_,?_,?_,rfl,?_,?_⟩
  · simp [Halted,queryArgsProgram,queryArgsState]
  · simp [queryArgsState,hZero]
  · simp [queryArgsState,hZero]
  · simp [queryArgsState,hZero]
  · simp [queryArgsState,hZero]
  · simp [queryArgsState]
  · intro i h0 h15 h17 h197
    simp [queryArgsState,Function.update_of_ne h0,Function.update_of_ne h15,
      Function.update_of_ne h17,Function.update_of_ne h197]
  · intro i h0 h1
    simp [queryArgsState,Function.update_of_ne h0,Function.update_of_ne h1]

end NLALargeAnnulusOuterPreparation
end
