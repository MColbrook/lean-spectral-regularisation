module

public import SpectralRegularisation.Implementation.BrentKungTraceUniformWork
public import SpectralRegularisation.Implementation.BrentKungTraceIntegralAlgebraWork
public import SpectralRegularisation.Implementation.PolynomialIntegrationProgramWork
public import SpectralRegularisation.Implementation.ComplexPolynomialScaleWork203502Dependency
public import SpectralRegularisation.Implementation.PolynomialExpRuntimeCallerWork
public import SpectralRegularisation.Implementation.PolynomialReverseMachineWork203502Dependency

@[expose] public section

noncomputable section
namespace NLABrentKungCharacteristicProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAExternalUniformMatrixBackend

def traceAssignments : List Assignment := [.literal 7 0,.add 11000 12000 7,
  .add 11001 12001 7,.add 11002 12002 7,.add 11003 12003 7]

def integrationAssignments : List Assignment := [.literal 7 0,.literal 8 1,.literal 9 2,
  .add 12020 16 7,.add 12021 17 7,.add 12022 12000 8,
  .mul 12023 9 12022,.add 12023 12021 12023,
  .mul 12024 9 12022,.add 12024 12023 12024,
  .add 0 12000 7,.add 15 12020 9,.add 16 12021 7]

def scaleAssignments : List Assignment := [.literal 7 0,.add 15 12021 7,.add 16 12022 7]
def scaleLiterals : Program := [.literal 8 (-1) 1,.literal 9 0 2,.halt]

def expAssignments : List Assignment := [.literal 7 0,.add 0 12022 7,.add 1 12022 7,
  .add 15 12021 7,.add 16 12023 7,.add 17 12024 7]

def reverseAssignments : List Assignment := [.literal 7 0,.add 12025 5018 7,
  .add 0 12022 7,.add 15 12023 7,.add 16 12021 7]

def returnAssignments : List Assignment := [.literal 7 0,
  .add 0 12022 7,.add 16 12021 7,.add 17 12025 7]

def blockLengths (backend : UniformBackend) (radix : ℕ) : List ℕ := [
  (program traceAssignments).length,(NLABrentKungTraceProgram.traceProgram backend radix).length,
  (program integrationAssignments).length,NLAPolynomialIntegrationMachine.integrationProgram.length,
  (program scaleAssignments).length,scaleLiterals.length,NLAComplexPolynomialScale.scaleProgram.length,
  (program expAssignments).length,(NLAPolynomialExpProgram.rootProgram radix).length,
  (program reverseAssignments).length,NLAPolynomialReverseMachine.reverseProgram.length,
  (program returnAssignments).length,1]

def address (backend : UniformBackend) (radix b : ℕ) : ℕ := ((blockLengths backend radix).take b).sum

def call (backend : UniformBackend) (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address backend radix b) (.copy 0 0 (address backend radix next)))

def block (backend : UniformBackend) (radix : ℕ) : ℕ → Program
  | 0 => call backend radix 0 1 (program traceAssignments)
  | 1 => call backend radix 1 2 (NLABrentKungTraceProgram.traceProgram backend radix)
  | 2 => call backend radix 2 3 (program integrationAssignments)
  | 3 => call backend radix 3 4 NLAPolynomialIntegrationMachine.integrationProgram
  | 4 => call backend radix 4 5 (program scaleAssignments)
  | 5 => call backend radix 5 6 scaleLiterals
  | 6 => call backend radix 6 7 NLAComplexPolynomialScale.scaleProgram
  | 7 => call backend radix 7 8 (program expAssignments)
  | 8 => call backend radix 8 9 (NLAPolynomialExpProgram.rootProgram radix)
  | 9 => call backend radix 9 10 (program reverseAssignments)
  | 10 => call backend radix 10 11 NLAPolynomialReverseMachine.reverseProgram
  | 11 => call backend radix 11 12 (program returnAssignments)
  | _ => [.halt]

def characteristicProgram (backend : UniformBackend) (radix : ℕ) : Program :=
  (List.range 13).flatMap (block backend radix)

def beforeBlocks (backend : UniformBackend) (radix b : ℕ) : Program :=
  ((List.range 13).take b).flatMap (block backend radix)

def afterBlocks (backend : UniformBackend) (radix b : ℕ) : Program :=
  ((List.range 13).drop (b+1)).flatMap (block backend radix)

def callResult (backend : UniformBackend) (radix b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address backend radix b) s) (address backend radix next)

def prepared (backend : UniformBackend) (radix b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  callResult backend radix b next (run args {s with pc:=0})

def characteristicClock (backend : UniformBackend) (radix e : ℕ) : ℝ :=
  NLABrentKungTraceProgram.traceClock backend radix e+(14*e+13:ℕ)+
  (18*(e+1)+7:ℕ)+NLAPolynomialExpExecution.expClock radix (e+1) (e+1)+(11*(e+1)+7:ℕ)+50

theorem block_length (backend : UniformBackend) (radix b : ℕ) (hb : b<13) :
    (block backend radix b).length=(blockLengths backend radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (backend : UniformBackend) (radix b : ℕ) (hb : b<13) :
    characteristicProgram backend radix=beforeBlocks backend radix b++block backend radix b++afterBlocks backend radix b := by
  interval_cases b <;> simp [characteristicProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (backend : UniformBackend) (radix b : ℕ) (hb : b<13) :
    (beforeBlocks backend radix b).length=address backend radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (backend : UniformBackend) (radix b next : ℕ) (kernel : Program) (hb : b<13)
    (hBlock : block backend radix b=call backend radix b next kernel) :
    characteristicProgram backend radix=embedProgram (beforeBlocks backend radix b) kernel (afterBlocks backend radix b)
      (.copy 0 0 (address backend radix next)) := by
  rw [root_split backend radix b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length backend radix b hb]

theorem execute_call (backend : UniformBackend) (radix b next : ℕ) (kernel : Program) (hb : b<13)
    (hBlock : block backend radix b=call backend radix b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address backend radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (characteristicProgram backend radix) (ticks+1) initial=some (callResult backend radix b next result) := by
  let source : MachineState := {initial with pc := 0}
  have hStart : relocateState (beforeBlocks backend radix b).length source=initial := by
    rw [beforeBlocks_length backend radix b hb]
    change {initial with pc := address backend radix b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute (beforeBlocks backend radix b) kernel (afterBlocks backend radix b)
    (.copy 0 0 (address backend radix next)) ticks source result he
  rw [←root_at_call backend radix b next kernel hb hBlock,hStart] at hTrace
  have hFetch := embedProgram_halt_target (beforeBlocks backend radix b) kernel (afterBlocks backend radix b)
    (.copy 0 0 (address backend radix next)) result hh
  rw [←root_at_call backend radix b next kernel hb hBlock] at hFetch
  rw [execute_add,hTrace,Option.bind_some]
  simpa only [callResult,beforeBlocks_length backend radix b hb] using
    NLAToomDFSController.copy_self_execute (characteristicProgram backend radix)
      (relocateState (beforeBlocks backend radix b).length result) (address backend radix next) hFetch

theorem root_halted (backend : UniformBackend) (radix : ℕ) (s : MachineState) (hpc : s.pc=address backend radix 12) :
    Halted (characteristicProgram backend radix) s := by
  change (characteristicProgram backend radix)[s.pc]?=some .halt
  rw [hpc,root_split backend radix 12 (by decide),←beforeBlocks_length backend radix 12 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks backend radix 12) (afterBlocks backend radix 12) .halt

end NLABrentKungCharacteristicProgram
