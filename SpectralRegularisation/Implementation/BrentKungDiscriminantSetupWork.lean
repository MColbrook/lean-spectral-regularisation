module

public import SpectralRegularisation.Implementation.BrentKungDiscriminantProgramWork

@[expose] public section
noncomputable section
namespace NLABrentKungDiscriminantSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAExternalUniformMatrixBackend
  NLABrentKungDiscriminantProgram

structure Inputs (n psrc qsrc B : ℕ) (s : MachineState) : Prop where
 degreeValue : s.indices 34000=n
 pSource : s.indices 34001=psrc
 qSource : s.indices 34002=qsrc
 arena : s.indices 34003=B

theorem setup_execution (backend : UniformBackend) (power : ℕ) (b next : ℕ) (args : List Assignment) (hb : b<21)
 (hBlock : block backend power b=call backend power b next (program args)) (s : MachineState) (hpc : s.pc=address backend power b) :
 execute (discriminantProgram backend power) (args.length+1) s=some (prepared backend power b next args s) := by
 obtain ⟨he,hh,hp⟩:=program_correct args {s with pc:=0} rfl
 exact execute_call backend power b next (program args) hb hBlock s _ hpc args.length he hh

theorem prepared_memory (backend : UniformBackend) (power : ℕ) (b next : ℕ) (args : List Assignment) (s : MachineState) :
 (prepared backend power b next args s).memory=s.memory := by
 dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
 rw [run_memory]

theorem prepared_registers (backend : UniformBackend) (power : ℕ) (b next : ℕ) (args : List Assignment) (s : MachineState) :
 (prepared backend power b next args s).registers=s.registers := by
 dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
 rw [run_reals]

theorem prepared_index (backend : UniformBackend) (power : ℕ) (b next r : ℕ) (args : List Assignment) (s : MachineState)
 (hOut : ∀ a∈args,r≠destination a) :
 (prepared backend power b next args s).indices r=s.indices r := by
 dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
 exact run_index_outside args {s with pc:=0} r hOut

theorem inputs_of_frame (n psrc qsrc B : ℕ) (s t : MachineState) (h : Inputs n psrc qsrc B s)
 (hFrame : ∀ r,34000≤r → r≤34003 → t.indices r=s.indices r) : Inputs n psrc qsrc B t :=
 ⟨(hFrame _ (by decide) (by decide)).trans h.degreeValue,
   (hFrame _ (by decide) (by decide)).trans h.pSource,
   (hFrame _ (by decide) (by decide)).trans h.qSource,
   (hFrame _ (by decide) (by decide)).trans h.arena⟩

theorem reduction_values (backend : UniformBackend) (power : ℕ) (n psrc qsrc B : ℕ) (s : MachineState)
 (h : Inputs n psrc qsrc B s) :
 NLABrentKungPencilReductionSetup.Inputs n psrc qsrc B (prepared backend power 0 1 reductionAssignments s) := by
 constructor <;> simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,
   reductionAssignments,run,applyAssignment,value,destination,h.degreeValue,h.pSource,h.qSource,h.arena]

theorem zero_values (backend : UniformBackend) (power : ℕ) (s : MachineState) :
 (prepared backend power 3 4 zeroAssignments s).indices 29300=1 ∧
 (prepared backend power 3 4 zeroAssignments s).indices 16=s.indices 33108 := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,zeroAssignments,
   run,applyAssignment,value,destination]

theorem critical_resultant_values (backend : UniformBackend) (power : ℕ) (s : MachineState) :
 let t:=prepared backend power 5 6 criticalResultantAssignments s
 t.indices 30000=s.indices 33106 ∧ t.indices 30001=s.indices 33104 ∧
 t.indices 30002=s.indices 33102 ∧ t.indices 30003=s.indices 33107 ∧
 t.indices 30004=s.indices 33105 ∧ t.indices 30005=s.indices 33103 ∧ t.indices 30006=s.indices 33108 := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,criticalResultantAssignments,
   run,applyAssignment,value,destination]

theorem stationary_resultant_values (backend : UniformBackend) (power : ℕ) (s : MachineState) :
 let t:=prepared backend power 7 8 stationaryResultantAssignments s
 t.indices 34510=s.indices 0 ∧ t.indices 34511=s.indices 16 ∧ t.indices 34512=s.indices 17 ∧
 t.indices 30000=s.indices 33100 ∧ t.indices 30001=s.indices 33104 ∧
 t.indices 30002=s.indices 33102 ∧ t.indices 30003=s.indices 33101 ∧
 t.indices 30004=s.indices 33105 ∧ t.indices 30005=s.indices 33103 ∧ t.indices 30006=s.indices 17 := by
 simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,stationaryResultantAssignments,
   run,applyAssignment,value,destination]

end NLABrentKungDiscriminantSetup
