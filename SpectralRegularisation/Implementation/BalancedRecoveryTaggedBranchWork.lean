module

public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

/-! Charged tag caching, physical branch selection and final source/tag restore.
The trace arguments are a local compiler contract; whole factor clients must
derive the chosen child execution from ordinary inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryTaggedBranch
open DeterministicSpectralRegularisation NLANaturalIndexCode

def cleanupAssignments : List Assignment :=
  [.literal 32013 0,.add 32002 33302 32013,.add 32011 32039 32013]

def inputState (s : MachineState) : MachineState :=
  {s with pc:=0,indices:=(Function.update
    (Function.update (Function.update s.indices 32013 0) 32039 (s.indices 32011)) 32014 2)}

def exitPC (first second : Program) : ℕ := 4+first.length+second.length

def branchHeader (first : Program) : Program :=
  [.indexLiteral 32013 0 1,.indexAdd 32039 32011 32013 2,
    .indexLiteral 32014 2 3,.indexBranchLT 32039 32014 4 (4+first.length)]

def jump (first second : Program) : Instruction := .copy 0 0 (exitPC first second)

def firstPart (first second : Program) : Program :=
  first.map (relocateInstruction 4 (jump first second))

def secondPart (first second : Program) : Program :=
  second.map (relocateInstruction (4+first.length) (jump first second))

def cleanupPart (first second : Program) : Program :=
  (program cleanupAssignments).map (relocateInstruction (exitPC first second) .halt)

def choiceProgram (first second : Program) : Program :=
  branchHeader first++firstPart first second++secondPart first second++cleanupPart first second

theorem first_view (first second : Program) :
    choiceProgram first second=embedProgram (branchHeader first) first
      (secondPart first second++cleanupPart first second) (jump first second) := by
  simp only [choiceProgram,embedProgram,branchHeader,List.length_cons,List.length_nil]
  simp only [firstPart,List.append_assoc]

theorem second_view (first second : Program) :
    choiceProgram first second=embedProgram (branchHeader first++firstPart first second) second
      (cleanupPart first second) (jump first second) := by
  simp only [choiceProgram,embedProgram,branchHeader,List.length_append,List.length_cons,List.length_nil,
    firstPart,List.length_map,secondPart,List.append_assoc]

theorem cleanup_view (first second : Program) :
    choiceProgram first second=embedProgram
      (branchHeader first++firstPart first second++secondPart first second) (program cleanupAssignments) [] .halt := by
  simp only [choiceProgram,embedProgram,branchHeader,List.length_append,List.length_cons,List.length_nil,
    firstPart,secondPart,List.length_map,cleanupPart,exitPC,List.append_nil]

theorem prefix_lengths (first second : Program) :
    (branchHeader first).length=4 ∧ (branchHeader first++firstPart first second).length=4+first.length ∧
      (branchHeader first++firstPart first second++secondPart first second).length=exitPC first second := by
  simp [branchHeader,firstPart,secondPart,exitPC] <;> omega

theorem setup_first (first second : Program) (s : MachineState) (hpc : s.pc=0)
    (hTag : s.indices 32011=1) :
    execute (choiceProgram first second) 4 s=some (relocateState 4 (inputState s)) := by
  simp [choiceProgram,branchHeader,execute,step,hpc,hTag,relocateState,inputState,
    Function.update_apply,firstPart,secondPart,cleanupPart]

theorem setup_second (first second : Program) (s : MachineState) (hpc : s.pc=0)
    (hTag : s.indices 32011=2) :
    execute (choiceProgram first second) 4 s=some (relocateState (4+first.length) (inputState s)) := by
  simp [choiceProgram,branchHeader,execute,step,hpc,hTag,relocateState,inputState,
    Function.update_apply,firstPart,secondPart,cleanupPart]

theorem cleanup_values (s : MachineState) :
    let t:=run cleanupAssignments s
    t.indices 32002=s.indices 33302 ∧ t.indices 32011=s.indices 32039 ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,i∉[32013,32002,32011] → t.indices i=s.indices i) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [cleanupAssignments,run,applyAssignment,destination,value]
  · simp [cleanupAssignments,run,applyAssignment,destination,value]
  · simp [cleanupAssignments,run,applyAssignment]
  · simp [cleanupAssignments,run,applyAssignment]
  · intro i hi;apply run_index_outside
    intro a ha;simp [cleanupAssignments] at ha
    rcases ha with rfl|rfl|rfl <;> simp_all [destination]

theorem execute_selected (first second selected : Program) (s u : MachineState) (ticks : ℕ)
    (hpc : s.pc=0)
    (hSelect : (s.indices 32011=1 ∧ selected=first) ∨ (s.indices 32011=2 ∧ selected=second))
    (hRun : execute selected ticks (inputState s)=some u) (hHalt : Halted selected u) :
    ∃ final,execute (choiceProgram first second) (4+ticks+1+3) s=some final ∧
      Halted (choiceProgram first second) final ∧
      final.indices 32002=u.indices 33302 ∧ final.indices 32011=u.indices 32039 ∧
      final.memory=u.memory ∧ final.registers=u.registers ∧
      (∀ i,i∉[32013,32002,32011] → final.indices i=u.indices i) := by
  let out:=run cleanupAssignments {u with pc:=0}
  obtain ⟨hClean,hCleanHalt,_⟩:=program_correct cleanupAssignments {u with pc:=0} rfl
  have hLen:=(prefix_lengths first second).2.2
  have hCleanRun:=embedProgram_execute
    (branchHeader first++firstPart first second++secondPart first second) (program cleanupAssignments) [] .halt
    3 {u with pc:=0} out (by simpa [cleanupAssignments,out] using hClean)
  rw [←cleanup_view first second,hLen] at hCleanRun
  have hCleanStop:=embedProgram_halt_target
    (branchHeader first++firstPart first second++secondPart first second) (program cleanupAssignments) [] .halt out hCleanHalt
  rw [←cleanup_view first second,hLen] at hCleanStop
  have hBefore : execute (choiceProgram first second) (4+ticks+1) s=
      some {u with pc:=exitPC first second} := by
    rcases hSelect with ⟨hTag,hSelected⟩|⟨hTag,hSelected⟩
    · have hBodyRun : execute first ticks (inputState s)=some u := by rw [←hSelected];exact hRun
      have hBodyHalt : Halted first u := by rw [←hSelected];exact hHalt
      have hSetup:=setup_first first second s hpc hTag
      have hBody:=embedProgram_execute (branchHeader first) first
        (secondPart first second++cleanupPart first second) (jump first second) ticks (inputState s) u hBodyRun
      rw [←first_view first second,(prefix_lengths first second).1] at hBody
      have hStop:=embedProgram_halt_target (branchHeader first) first
        (secondPart first second++cleanupPart first second) (jump first second) u hBodyHalt
      rw [←first_view first second,(prefix_lengths first second).1] at hStop
      have hReturn : execute (choiceProgram first second) 1 (relocateState 4 u)=
          some {u with pc:=exitPC first second} := by
        dsimp only [relocateState] at hStop
        simp [execute,step,hStop,jump,relocateState]
      exact NLAScalarTrialSelector.execute_trans _ (4+ticks) 1 s _ _
        (NLAScalarTrialSelector.execute_trans _ 4 ticks s _ _ hSetup hBody) hReturn
    · have hBodyRun : execute second ticks (inputState s)=some u := by rw [←hSelected];exact hRun
      have hBodyHalt : Halted second u := by rw [←hSelected];exact hHalt
      have hSetup:=setup_second first second s hpc hTag
      have hBody:=embedProgram_execute (branchHeader first++firstPart first second) second
        (cleanupPart first second) (jump first second) ticks (inputState s) u hBodyRun
      rw [←second_view first second,(prefix_lengths first second).2.1] at hBody
      have hStop:=embedProgram_halt_target (branchHeader first++firstPart first second) second
        (cleanupPart first second) (jump first second) u hBodyHalt
      rw [←second_view first second,(prefix_lengths first second).2.1] at hStop
      have hReturn : execute (choiceProgram first second) 1 (relocateState (4+first.length) u)=
          some {u with pc:=exitPC first second} := by
        dsimp only [relocateState] at hStop
        simp [execute,step,hStop,jump,relocateState]
      exact NLAScalarTrialSelector.execute_trans _ (4+ticks) 1 s _ _
        (NLAScalarTrialSelector.execute_trans _ 4 ticks s _ _ hSetup hBody) hReturn
  have hAll:=NLAScalarTrialSelector.execute_trans _ (4+ticks+1) 3 s _ _ hBefore
    (by simpa [relocateState] using hCleanRun)
  obtain ⟨hSource,hTag,hMem,hReal,hIdx⟩:=cleanup_values {u with pc:=0}
  exact ⟨relocateState (exitPC first second) out,hAll,hCleanStop,hSource,hTag,hMem,hReal,hIdx⟩

end NLABalancedRecoveryTaggedBranch
end
