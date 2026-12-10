module

public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry.IndexTest
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
/-- This generalizes the two-branch relocation proof of
`NLARootBatch.MixedReference.branch_high/branch_low` to arbitrary physical
index ports. Both branch programs and the two ports are fixed in the code. -/
def header (lo hi:ℕ) (yes:Program):Program:=[.indexBranchLT lo hi 1 (1+yes.length)]
def pre (lo hi:ℕ) (yes:Program):Program:=header lo hi yes ++ yes.map (relocateInstruction 1 .halt)
def code (lo hi:ℕ) (yes no:Program):Program:=embedProgram (pre lo hi yes) no [] .halt
theorem true_view (lo hi:ℕ) (yes no:Program):
    code lo hi yes no=embedProgram (header lo hi yes) yes (no.map (relocateInstruction (pre lo hi yes).length .halt)) .halt:=by
  simp [code,embedProgram,pre,header]
theorem take_true (lo hi:ℕ) (yes no:Program) (a f:MachineState) (t:ℕ) (pc:a.pc=0)
    (take:a.indices lo<a.indices hi) (run:execute yes t {a with pc:=0}=some f) (halt:Halted yes f):
    execute (code lo hi yes no) (1+t) a=some (relocateState 1 f) ∧ Halted (code lo hi yes no) (relocateState 1 f):=by
  have first:execute (code lo hi yes no) 1 a=some (relocateState 1 {a with pc:=0}):=by
    simp [execute,step,code,pre,header,embedProgram,pc,take,relocateState]
  let rest:=no.map (relocateInstruction (pre lo hi yes).length .halt)
  have done:=embedProgram_execute (header lo hi yes) yes rest .halt t {a with pc:=0} f run
  have stop:=embedProgram_halt_target (header lo hi yes) yes rest .halt f halt
  constructor
  · rw [execute_add,first,Option.bind_some,true_view];exact done
  · rw [true_view];exact stop
theorem take_false (lo hi:ℕ) (yes no:Program) (a f:MachineState) (t:ℕ) (pc:a.pc=0)
    (take:a.indices hi≤a.indices lo) (run:execute no t {a with pc:=0}=some f) (halt:Halted no f):
    execute (code lo hi yes no) (1+t) a=some (relocateState (pre lo hi yes).length f) ∧
      Halted (code lo hi yes no) (relocateState (pre lo hi yes).length f):=by
  have first:execute (code lo hi yes no) 1 a=some (relocateState (pre lo hi yes).length {a with pc:=0}):=by
    simp [execute,step,code,pre,header,embedProgram,pc,not_lt.mpr take,relocateState,Nat.add_comm 1 yes.length]
  have done:=embedProgram_execute (pre lo hi yes) no [] .halt t {a with pc:=0} f run
  have stop:=embedProgram_halt_target (pre lo hi yes) no [] .halt f halt
  exact ⟨by rw [execute_add,first,Option.bind_some];exact done,stop⟩
end NLARootBatch.MomentGeometry.IndexTest
end
