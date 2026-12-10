module

public import SpectralRegularisation.Implementation.NodewiseCompletionWork

@[expose] public section

noncomputable section
namespace NLANodewiseCompleteProgram
open DeterministicSpectralRegularisation NLANodewiseQuotient NLANodewiseCompletion

/-- Ordinary runtime n0; numerator/nodeA/nodeB/output/diagonal bases20..24. -/
def entryCode : Program := [
  .indexLiteral 1 1 1,.indexLiteral 4 0 2,.indexLiteral 7 2 3,
  .indexBranchLT 4 0 4 61,.indexLiteral 5 0 5,.indexBranchLT 5 0 6 60,
  .indexMul 15 4 0 7,.indexAdd 15 15 5 8,.indexMul 15 15 7 9,
  .indexAdd 18 23 15 10,.indexAdd 15 20 15 11,
  .indexMul 16 4 7 12,.indexAdd 16 21 16 13,
  .indexMul 17 5 7 14,.indexAdd 17 22 17 15,
  .indexMul 19 4 7 16,.indexAdd 19 24 19 17]

def suffix : Program := [.indexAdd 4 4 1 3,.halt]
def completeProgram : Program :=
  embedProgram entryCode completionProgram suffix (.indexAdd 5 5 1 5)

theorem entryCode_length : entryCode.length = 17 := rfl
theorem completeProgram_length : completeProgram.length = 62 := rfl

def ready (s : MachineState) : MachineState :=
  {s with pc := 3,indices := Function.update (Function.update (Function.update s.indices 1 1) 4 0) 7 2}

def addressed (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 15 (s.indices 4*s.indices 0)
  let ix := Function.update ix 15 (s.indices 4*s.indices 0+s.indices 5)
  let ix := Function.update ix 15 ((s.indices 4*s.indices 0+s.indices 5)*s.indices 7)
  let ix := Function.update ix 18 (s.indices 23+(s.indices 4*s.indices 0+s.indices 5)*s.indices 7)
  let ix := Function.update ix 15 (s.indices 20+(s.indices 4*s.indices 0+s.indices 5)*s.indices 7)
  let ix := Function.update ix 16 (s.indices 4*s.indices 7)
  let ix := Function.update ix 16 (s.indices 21+s.indices 4*s.indices 7)
  let ix := Function.update ix 17 (s.indices 5*s.indices 7)
  let ix := Function.update ix 17 (s.indices 22+s.indices 5*s.indices 7)
  let ix := Function.update ix 19 (s.indices 4*s.indices 7)
  {s with pc := 17,indices := Function.update ix 19 (s.indices 24+s.indices 4*s.indices 7)}

def bodyResult (s : MachineState) : MachineState :=
  relocateState 17 (completedState {addressed s with pc := 0})

def advanceColumn (s : MachineState) : MachineState :=
  {s with pc := 5,indices := Function.update s.indices 5 (s.indices 5+s.indices 1)}
def resetColumn (s : MachineState) : MachineState :=
  {s with pc := 5,indices := Function.update s.indices 5 0}
def advanceRow (s : MachineState) : MachineState :=
  {s with pc := 3,indices := Function.update s.indices 4 (s.indices 4+s.indices 1)}

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute completeProgram 3 s = some (ready s) := by
  simp [execute,step,completeProgram,embedProgram,entryCode,suffix,completionProgram,hpc,ready]

theorem addressed_execute (s : MachineState) (hpc : s.pc = 6) :
    execute completeProgram 11 s = some (addressed s) := by
  simp [execute,step,completeProgram,embedProgram,entryCode,suffix,completionProgram,hpc,addressed]

theorem body_execute (s : MachineState) (hpc : s.pc = 6) :
    ∃ ticks, execute completeProgram ticks s = some (bodyResult s) ∧ ticks ≤ 47 := by
  obtain ⟨ticks,out,he,ht,hh,hp,hv,hm,hi,hr,hOut⟩ :=
    completionProgram_correct {addressed s with pc := 0} rfl
  rw [hOut] at he
  have hStart : relocateState entryCode.length {addressed s with pc := 0} = addressed s := rfl
  have hc := embedProgram_execute entryCode completionProgram suffix (.indexAdd 5 5 1 5)
    ticks {addressed s with pc := 0} (completedState {addressed s with pc := 0}) he
  rw [hStart] at hc
  refine ⟨11+ticks,?_,by omega⟩
  rw [execute_add,addressed_execute s hpc,Option.bind_some]
  exact hc

theorem body_pc (s : MachineState) : (bodyResult s).pc = 59 := by
  simp [bodyResult,relocateState,completedState_pc]

theorem body_indices (s : MachineState) (i : ℕ)
    (hi : i ≠ 1 ∧ i ≠ 3 ∧ i ≠ 15 ∧ i ≠ 16 ∧ i ≠ 17 ∧ i ≠ 18 ∧ i ≠ 19) :
    (bodyResult s).indices i = s.indices i := by
  unfold bodyResult
  rw [show (relocateState 17 (completedState {addressed s with pc := 0})).indices i =
      (completedState {addressed s with pc := 0}).indices i by rfl,
    completedState_indices _ i hi.1 hi.2.1]
  simp [addressed,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1,hi.2.2.2.2.2.1,hi.2.2.2.2.2.2]

theorem body_one (s : MachineState) : (bodyResult s).indices 1 = 1 :=
  completedState_one {addressed s with pc := 0}

theorem body_registers (s : MachineState) (i : ℕ) (hi : 10 ≤ i) :
    (bodyResult s).registers i = s.registers i :=
  completedState_registers {addressed s with pc := 0} i hi

theorem body_with_pc (s : MachineState) (pc : ℕ) : bodyResult {s with pc := pc} = bodyResult s := rfl

theorem body_memory (s : MachineState) (hTwo : s.indices 7 = 2) :
    (bodyResult s).memory =
      let a := complexWord s.memory (s.indices 21+2*s.indices 4)
      let b := complexWord s.memory (s.indices 22+2*s.indices 5)
      let z := if a = b then complexWord s.memory (s.indices 24+2*s.indices 4)
        else complexWord s.memory (s.indices 20+2*(s.indices 4*s.indices 0+s.indices 5))/(a-b)
      Function.update (Function.update s.memory
        (s.indices 23+2*(s.indices 4*s.indices 0+s.indices 5)) z.re)
        (s.indices 23+2*(s.indices 4*s.indices 0+s.indices 5)+1) z.im := by
  change (completedState {addressed s with pc := 0}).memory = _
  rw [completedState_memory]
  simp [addressed,hTwo,Nat.mul_comm]

end NLANodewiseCompleteProgram
