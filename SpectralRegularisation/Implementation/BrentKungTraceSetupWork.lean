module

public import SpectralRegularisation.Implementation.BrentKungTraceProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungTraceSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAExternalUniformMatrixBackend
  NLABrentKungTraceProgram

structure Inputs (e source mbase B : ℕ) (s : MachineState) : Prop where
  degree : s.indices 11000=e
  sourceBase : s.indices 11001=source
  modulusBase : s.indices 11002=mbase
  workspace : s.indices 11003=B

structure Cache (radix e source mbase B : ℕ) (s : MachineState) : Prop extends Inputs e source mbase B s where
  side : s.indices 11020=NLABrentKungPowerFamiliesProgram.side e
  transposeBase : s.indices 11022=NLABrentKungPowerFamiliesProgram.transposeBase e B
  laurentBase : s.indices 11023=NLABrentKungPowerFamiliesProgram.laurentBase e B
  outputBase : s.indices 11024=NLABrentKungPowerFamiliesProgram.workBase e B
  arenaBase : s.indices 11025=NLABrentKungPowerFamiliesProgram.workspaceEnd radix e B

theorem setup_execution (backend : UniformBackend) (radix b next : ℕ) (args : List Assignment) (hb : b<6)
    (hBlock : block backend radix b=call backend radix b next (program args)) (s : MachineState)
    (hpc : s.pc=address backend radix b) :
    execute (traceProgram backend radix) (args.length+1) s=some (prepared backend radix b next args s) := by
  obtain ⟨he,hh,hp⟩ := program_correct args {s with pc:=0} rfl
  exact execute_call backend radix b next (program args) hb hBlock s _ hpc args.length he hh

theorem prepared_memory (backend : UniformBackend) (radix b next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared backend radix b next args s).memory=s.memory := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_memory]

theorem prepared_registers (backend : UniformBackend) (radix b next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared backend radix b next args s).registers=s.registers := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_reals]

theorem prepared_index (backend : UniformBackend) (radix b next r : ℕ) (args : List Assignment) (s : MachineState)
    (hOut : ∀ a∈args,r≠destination a) :
    (prepared backend radix b next args s).indices r=s.indices r := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  exact run_index_outside args {s with pc:=0} r hOut

theorem Inputs.transfer (e source mbase B : ℕ) {s t : MachineState} (h : Inputs e source mbase B s)
    (hFrame : ∀ r,11000≤r → t.indices r=s.indices r) : Inputs e source mbase B t :=
  ⟨(hFrame _ (by decide)).trans h.degree,(hFrame _ (by decide)).trans h.sourceBase,
    (hFrame _ (by decide)).trans h.modulusBase,(hFrame _ (by decide)).trans h.workspace⟩

theorem Cache.transfer (radix e source mbase B : ℕ) {s t : MachineState} (h : Cache radix e source mbase B s)
    (hFrame : ∀ r,11000≤r → t.indices r=s.indices r) : Cache radix e source mbase B t :=
  ⟨h.toInputs.transfer e source mbase B hFrame,(hFrame _ (by decide)).trans h.side,
    (hFrame _ (by decide)).trans h.transposeBase,(hFrame _ (by decide)).trans h.laurentBase,
    (hFrame _ (by decide)).trans h.outputBase,(hFrame _ (by decide)).trans h.arenaBase⟩

theorem family_values (backend : UniformBackend) (radix e source mbase B : ℕ) (s : MachineState)
    (h : Inputs e source mbase B s) :
    let ready := prepared backend radix 0 1 familyAssignments s
    ready.indices 10000=e ∧ ready.indices 10001=source ∧ ready.indices 10002=mbase ∧ ready.indices 10003=B := by
  simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,familyAssignments,
    run,applyAssignment,value,destination,h.degree,h.sourceBase,h.modulusBase,h.workspace]

end NLABrentKungTraceSetup
