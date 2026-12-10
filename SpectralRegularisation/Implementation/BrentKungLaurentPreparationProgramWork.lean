module

public import SpectralRegularisation.Implementation.TruncatedReciprocalMachineWork
public import SpectralRegularisation.Implementation.PolynomialReverseMachineWork203502Dependency
public import SpectralRegularisation.Implementation.ToomProductBackendWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Fixed code constructs the common reciprocal of the reversed monic modulus.
The reciprocal is a formal-series reciprocal at infinity, computed from raw M.
It is not an inverse of an arbitrary denominator modulo M. -/

noncomputable section
namespace NLABrentKungLaurentPreparationProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Raw inputs2800=e,2801=modulus address,2802=workspace base. -/
def initialAssignments : List Assignment := [
  .literal 7 0,.literal 2825 2,.literal 2826 1,.add 2820 2800 2826,
  .mul 2821 2820 2825,.add 2821 2802 2821,
  .add 0 2820 7,.add 15 2801 7,.add 16 2802 7]

def reciprocalAssignments : List Assignment := [
  .literal 7 0,.add 1041 2820 7,.add 1042 2820 7,.add 1040 2802 7,.add 1026 2821 7]

def returnAssignments (radix : ℕ) : List Assignment := [
  .literal 7 0,.literal 2826 2,.literal 2827 (10+67*radix),.add 2824 1024 7,
  .mul 2828 2824 2826,.add 2828 2828 2821,
  .mul 2829 2824 2827,.add 2829 2829 2821,
  .add 0 2824 7,.add 1 2820 7,.add 16 2828 7,.add 17 2829 7]

def reciprocalCode (radix : ℕ) : Program :=
  NLATruncatedReciprocalMachine.reciprocalProgram (NLAToomRootProgram.rootProgram radix)

def blockLengths (radix : ℕ) : List ℕ := [
  (program initialAssignments).length,NLAPolynomialReverseMachine.reverseProgram.length,
  (program reciprocalAssignments).length,(reciprocalCode radix).length,
  (program (returnAssignments radix)).length,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum

def call (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))

def block (radix : ℕ) : ℕ → Program
  | 0 => call radix 0 1 (program initialAssignments)
  | 1 => call radix 1 2 NLAPolynomialReverseMachine.reverseProgram
  | 2 => call radix 2 3 (program reciprocalAssignments)
  | 3 => call radix 3 4 (reciprocalCode radix)
  | 4 => call radix 4 5 (program (returnAssignments radix))
  | _ => [.halt]

def preparationProgram (radix : ℕ) : Program := (List.range 6).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 6).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 6).drop (b+1)).flatMap (block radix)
def callResult (radix b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address radix b) s) (address radix next)
def prepared (radix b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  callResult radix b next (run args {s with pc := 0})

def capacity (e : ℕ) : ℕ := NLATruncatedReciprocalMachine.workCapacity (e+1) (e+1)
def reciprocalBase (e B : ℕ) : ℕ := B+2*(e+1)
def inverseBase (e B : ℕ) : ℕ := reciprocalBase e B+2*capacity e
def workspaceEnd (radix e B : ℕ) : ℕ := reciprocalBase e B+(10+67*radix)*capacity e
def preparationClock (radix e : ℕ) : ℕ :=
  Nat.clog 2 (e+1)*(2*NLAToomRootExecution.rootClock radix (capacity e)+48*capacity e+102)+
    38*capacity e+3*Nat.clog 2 (e+1)+11*(e+1)+163

theorem block_length (radix b : ℕ) (hb : b<6) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (radix b : ℕ) (hb : b<6) :
    preparationProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;> simp [preparationProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b<6) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (radix b next : ℕ) (kernel : Program) (hb : b<6)
    (hBlock : block radix b=call radix b next kernel) :
    preparationProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (.copy 0 0 (address radix next)) := by
  rw [root_split radix b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b hb]

theorem execute_call (radix b next : ℕ) (kernel : Program) (hb : b<6)
    (hBlock : block radix b=call radix b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (preparationProgram radix) (ticks+1) initial=some (callResult radix b next result) := by
  let source : MachineState := {initial with pc := 0}
  have hStart : relocateState (beforeBlocks radix b).length source=initial := by
    rw [beforeBlocks_length radix b hb]
    change {initial with pc := address radix b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks radix b) kernel (afterBlocks radix b)
    (.copy 0 0 (address radix next)) ticks source result he
  rw [←root_at_call radix b next kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks radix b) kernel (afterBlocks radix b)
    (.copy 0 0 (address radix next)) result hh
  rw [←root_at_call radix b next kernel hb hBlock] at hFetch
  rw [execute_add,hTrace,Option.bind_some]
  simpa only [callResult,beforeBlocks_length radix b hb] using
    NLAToomDFSController.copy_self_execute (preparationProgram radix)
      (relocateState (beforeBlocks radix b).length result) (address radix next) hFetch

theorem root_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 5) :
    Halted (preparationProgram radix) s := by
  change (preparationProgram radix)[s.pc]?=some .halt
  rw [hpc,root_split radix 5 (by decide),←beforeBlocks_length radix 5 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 5) (afterBlocks radix 5) .halt

end NLABrentKungLaurentPreparationProgram
