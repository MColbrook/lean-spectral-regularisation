module

public import SpectralRegularisation.Implementation.BrentKungCharacteristicProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungCharacteristicSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAExternalUniformMatrixBackend
  NLABrentKungCharacteristicProgram

def traceBase (e B : ℕ) : ℕ := NLABrentKungPowerFamiliesProgram.workBase e B
def integratedBase (backend : UniformBackend) (radix e B : ℕ) : ℕ :=
  NLABrentKungTraceGeometry.workspaceEnd backend radix e B
def reciprocalBase (backend : UniformBackend) (radix e B : ℕ) : ℕ := integratedBase backend radix e B+2*(e+1)
def expArena (backend : UniformBackend) (radix e B : ℕ) : ℕ := reciprocalBase backend radix e B+2*(e+1)
def capacity (e : ℕ) : ℕ := 2^Nat.clog 2 (e+1)
def workspaceEnd (backend : UniformBackend) (radix e B : ℕ) : ℕ :=
  NLAPolynomialExpLayout.workspaceEnd radix (capacity e) (expArena backend radix e B)

structure Inputs (e source mbase B : ℕ) (s : MachineState) : Prop where
  degree : s.indices 12000=e
  sourceBase : s.indices 12001=source
  modulusBase : s.indices 12002=mbase
  workspace : s.indices 12003=B

structure Cache (backend : UniformBackend) (radix e source mbase B : ℕ) (s : MachineState) : Prop
    extends Inputs e source mbase B s where
  tracePointer : s.indices 12020=traceBase e B
  integratedPointer : s.indices 12021=integratedBase backend radix e B
  count : s.indices 12022=e+1
  reciprocalPointer : s.indices 12023=reciprocalBase backend radix e B
  expPointer : s.indices 12024=expArena backend radix e B

theorem setup_execution (backend : UniformBackend) (radix b next : ℕ) (args : List Assignment) (hb : b<13)
    (hBlock : block backend radix b=call backend radix b next (program args)) (s : MachineState)
    (hpc : s.pc=address backend radix b) :
    execute (characteristicProgram backend radix) (args.length+1) s=some (prepared backend radix b next args s) := by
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
    (hFrame : ∀ r,12000≤r → t.indices r=s.indices r) : Inputs e source mbase B t :=
  ⟨(hFrame _ (by decide)).trans h.degree,(hFrame _ (by decide)).trans h.sourceBase,
    (hFrame _ (by decide)).trans h.modulusBase,(hFrame _ (by decide)).trans h.workspace⟩

theorem Cache.transfer (backend : UniformBackend) (radix e source mbase B : ℕ) {s t : MachineState}
    (h : Cache backend radix e source mbase B s)
    (hFrame : ∀ r,12000≤r → t.indices r=s.indices r) : Cache backend radix e source mbase B t :=
  ⟨h.toInputs.transfer e source mbase B hFrame,(hFrame _ (by decide)).trans h.tracePointer,
    (hFrame _ (by decide)).trans h.integratedPointer,(hFrame _ (by decide)).trans h.count,
    (hFrame _ (by decide)).trans h.reciprocalPointer,(hFrame _ (by decide)).trans h.expPointer⟩

theorem trace_values (backend : UniformBackend) (radix e source mbase B : ℕ) (s : MachineState)
    (h : Inputs e source mbase B s) :
    let ready := prepared backend radix 0 1 traceAssignments s
    NLABrentKungTraceSetup.Inputs e source mbase B ready := by
  constructor <;> simp [prepared,callResult,NLAToomDFSController.jumpState,relocateState,traceAssignments,
    run,applyAssignment,value,destination,h.degree,h.sourceBase,h.modulusBase,h.workspace]

end NLABrentKungCharacteristicSetup
