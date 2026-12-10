module

public import SpectralRegularisation.Implementation.BrentKungRepresentativeProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungRepresentativeSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAExternalUniformMatrixBackend
 NLABrentKungRepresentativeProgram

structure Inputs (NP NQ e a b m B : ℕ) (s : MachineState) : Prop where
 leftCount : s.indices 25000=NP
 rightCount : s.indices 25001=NQ
 degreeValue : s.indices 25002=e
 leftBase : s.indices 25003=a
 rightBase : s.indices 25004=b
 modulusBase : s.indices 25005=m
 workspace : s.indices 25006=B

theorem setup_execution (backend : UniformBackend) (radix stage next : ℕ) (args : List Assignment)
 (hb : stage<5) (hBlock : block backend radix stage=call backend radix stage next (program args))
 (s : MachineState) (hpc : s.pc=address backend radix stage) :
 execute (representativeProgram backend radix) (args.length+1) s=
   some (prepared backend radix stage next args s) := by
 obtain ⟨he,hh,hp⟩ := program_correct args {s with pc := 0} rfl
 exact execute_call backend radix stage next (program args) hb hBlock s _ hpc args.length he hh

theorem prepared_memory (backend : UniformBackend) (radix stage next : ℕ) (args : List Assignment) (s : MachineState) :
 (prepared backend radix stage next args s).memory=s.memory := by
 dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
 rw [run_memory]

theorem prepared_registers (backend : UniformBackend) (radix stage next : ℕ) (args : List Assignment) (s : MachineState) :
 (prepared backend radix stage next args s).registers=s.registers := by
 dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
 rw [run_reals]

theorem prepared_index (backend : UniformBackend) (radix stage next r : ℕ) (args : List Assignment)
 (s : MachineState) (hOut : ∀ x∈args,r≠destination x) :
 (prepared backend radix stage next args s).indices r=s.indices r := by
 dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
 exact run_index_outside args {s with pc := 0} r hOut

theorem product_values (s : MachineState) :
 (run productAssignments s).indices 24000=s.indices 25002 ∧
 (run productAssignments s).indices 24001=s.indices 25000 ∧
 (run productAssignments s).indices 24002=s.indices 25001 ∧
 (run productAssignments s).indices 24003=s.indices 25003 ∧
 (run productAssignments s).indices 24004=s.indices 25004 ∧
 (run productAssignments s).indices 24005=s.indices 25005 ∧
 (run productAssignments s).indices 24006=s.indices 25006 := by
 simp [productAssignments,run,applyAssignment,value,destination]

theorem characteristic_values (s : MachineState) :
 (run characteristicAssignments s).indices 12000=s.indices 25002 ∧
 (run characteristicAssignments s).indices 12001=s.indices 16 ∧
 (run characteristicAssignments s).indices 12002=s.indices 25005 ∧
 (run characteristicAssignments s).indices 12003=s.indices 17 := by
 simp [characteristicAssignments,run,applyAssignment,value,destination]

theorem inputs_of_frame (NP NQ e a b m B : ℕ) (s t : MachineState)
 (h : Inputs NP NQ e a b m B s)
 (hFrame : ∀ r,25000≤r → r≤25006 → t.indices r=s.indices r) :
 Inputs NP NQ e a b m B t := by
 exact ⟨(hFrame 25000 (by decide) (by decide)).trans h.leftCount,
   (hFrame 25001 (by decide) (by decide)).trans h.rightCount,
   (hFrame 25002 (by decide) (by decide)).trans h.degreeValue,
   (hFrame 25003 (by decide) (by decide)).trans h.leftBase,
   (hFrame 25004 (by decide) (by decide)).trans h.rightBase,
   (hFrame 25005 (by decide) (by decide)).trans h.modulusBase,
   (hFrame 25006 (by decide) (by decide)).trans h.workspace⟩

end NLABrentKungRepresentativeSetup
