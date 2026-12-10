module

public import SpectralRegularisation.Implementation.BrentKungPencilReductionProgramWork

@[expose] public section
noncomputable section
namespace NLABrentKungPencilReductionSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABrentKungPencilReductionProgram

structure Inputs (n psrc qsrc B : ℕ) (s : MachineState) : Prop where
 degreeValue : s.indices 33000=n
 pSource : s.indices 33001=psrc
 qSource : s.indices 33002=qsrc
 arena : s.indices 33003=B

theorem setup_execution (power b next : ℕ) (args : List Assignment) (hb : b<10)
 (hBlock : block power b=call power b next (program args)) (s : MachineState) (hpc : s.pc=address power b) :
 execute (reductionProgram power) (args.length+1) s=some (prepared power b next args s) := by
 obtain ⟨he,hh,hp⟩:=program_correct args {s with pc:=0} rfl
 exact execute_call power b next (program args) hb hBlock s _ hpc args.length he hh

theorem prepared_memory (power b next : ℕ) (args : List Assignment) (s : MachineState) :
 (prepared power b next args s).memory=s.memory := by
 dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
 rw [run_memory]
theorem prepared_registers (power b next : ℕ) (args : List Assignment) (s : MachineState) :
 (prepared power b next args s).registers=s.registers := by
 dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
 rw [run_reals]
theorem prepared_index (power b next r : ℕ) (args : List Assignment) (s : MachineState)
 (hOut : ∀ a∈args,r≠destination a) :
 (prepared power b next args s).indices r=s.indices r := by
 dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
 exact run_index_outside args {s with pc:=0} r hOut

theorem inputs_of_frame (n psrc qsrc B : ℕ) (s t : MachineState) (h : Inputs n psrc qsrc B s)
 (hFrame : ∀ r,33000≤r → r≤33003 → t.indices r=s.indices r) : Inputs n psrc qsrc B t := by
 exact ⟨(hFrame _ (by decide) (by decide)).trans h.degreeValue,
   (hFrame _ (by decide) (by decide)).trans h.pSource,
   (hFrame _ (by decide) (by decide)).trans h.qSource,
   (hFrame _ (by decide) (by decide)).trans h.arena⟩

theorem gcd_values (power n psrc qsrc B : ℕ) (s : MachineState) (h : Inputs n psrc qsrc B s) :
 (prepared power 0 1 gcdAssignments s).indices 33120=n+1 ∧
 (prepared power 0 1 gcdAssignments s).indices 2000=n+1 ∧
 (prepared power 0 1 gcdAssignments s).indices 2001=n+1 ∧
 (prepared power 0 1 gcdAssignments s).indices 2002=psrc ∧
 (prepared power 0 1 gcdAssignments s).indices 2003=qsrc ∧
 (prepared power 0 1 gcdAssignments s).indices 2004=B := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,gcdAssignments,run,applyAssignment,value,destination,
   h.degreeValue,h.pSource,h.qSource,h.arena]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem numeratorAssignments_values (power : ℕ) (s : MachineState) :
 (prepared power 2 3 numeratorAssignments s).indices 33100=s.indices 0 ∧
 (prepared power 2 3 numeratorAssignments s).indices 33101=s.indices 15 ∧
 (prepared power 2 3 numeratorAssignments s).indices 33109=s.indices 1 ∧
 (prepared power 2 3 numeratorAssignments s).indices 33110=s.indices 18 ∧
 (prepared power 2 3 numeratorAssignments s).indices 1041=s.indices 33120 ∧
 (prepared power 2 3 numeratorAssignments s).indices 1045=s.indices 0 ∧
 (prepared power 2 3 numeratorAssignments s).indices 1040=s.indices 33001 ∧
 (prepared power 2 3 numeratorAssignments s).indices 1044=s.indices 15 ∧
 (prepared power 2 3 numeratorAssignments s).indices 1047=s.indices 18 := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,numeratorAssignments,run,applyAssignment,value,destination,Nat.mul_comm]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem denominatorAssignments_values (power : ℕ) (s : MachineState) :
 (prepared power 4 5 (denominatorAssignments power) s).indices 33102=s.indices 1024 ∧
 (prepared power 4 5 (denominatorAssignments power) s).indices 33103=s.indices 1026+2*s.indices 1024 ∧
 (prepared power 4 5 (denominatorAssignments power) s).indices 33111=s.indices 1026+(10+67*(2^power))*s.indices 1024 ∧
 (prepared power 4 5 (denominatorAssignments power) s).indices 1041=s.indices 33120 ∧
 (prepared power 4 5 (denominatorAssignments power) s).indices 1045=s.indices 33100 ∧
 (prepared power 4 5 (denominatorAssignments power) s).indices 1040=s.indices 33002 ∧
 (prepared power 4 5 (denominatorAssignments power) s).indices 1044=s.indices 33101 ∧
 (prepared power 4 5 (denominatorAssignments power) s).indices 1047=s.indices 1026+(10+67*(2^power))*s.indices 1024 := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,denominatorAssignments,run,applyAssignment,value,destination,Nat.mul_comm]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem criticalAssignments_values (power : ℕ) (s : MachineState) :
 (prepared power 6 7 (criticalAssignments power) s).indices 33104=s.indices 1024 ∧
 (prepared power 6 7 (criticalAssignments power) s).indices 33105=s.indices 1026+2*s.indices 1024 ∧
 (prepared power 6 7 (criticalAssignments power) s).indices 33112=s.indices 1026+(10+67*(2^power))*s.indices 1024 ∧
 (prepared power 6 7 (criticalAssignments power) s).indices 31000=s.indices 33102 ∧
 (prepared power 6 7 (criticalAssignments power) s).indices 31001=s.indices 1024 ∧
 (prepared power 6 7 (criticalAssignments power) s).indices 31002=s.indices 33103 ∧
 (prepared power 6 7 (criticalAssignments power) s).indices 31003=s.indices 1026+2*s.indices 1024 ∧
 (prepared power 6 7 (criticalAssignments power) s).indices 31004=s.indices 1026+(10+67*(2^power))*s.indices 1024 := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,criticalAssignments,run,applyAssignment,value,destination,Nat.mul_comm]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem returnAssignments_values (power : ℕ) (s : MachineState) :
 (prepared power 8 9 returnAssignments s).indices 33106=s.indices 0 ∧
 (prepared power 8 9 returnAssignments s).indices 33107=s.indices 16 ∧
 (prepared power 8 9 returnAssignments s).indices 33108=s.indices 17 := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,returnAssignments,run,applyAssignment,value,destination,Nat.mul_comm]

end NLABrentKungPencilReductionSetup
