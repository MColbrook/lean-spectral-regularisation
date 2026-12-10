module

public import SpectralRegularisation.Implementation.BrentKungPowerTableRuntimeWork
public import SpectralRegularisation.Implementation.BrentKungLaurentTableRuntimeWork
public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeCallerWork
public import SpectralRegularisation.Implementation.BrentKungStrictCapacityWork
public import SpectralRegularisation.Implementation.BrentKungBabyGiantAlgebraWork

@[expose] public section

/-! A fixed sequence computes strict square capacity and prepares actual baby,
giant, transposed-baby and Laurent tables from raw representatives/modulus. -/
noncomputable section
namespace NLABrentKungPowerFamiliesProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Inputs10000=e,10001=s,10002=M,10003=allocation base. Original e is retained. -/
def initialAssignments : List Assignment := [.literal 7 0,.add 105 10000 7]

def layoutAssignments : List Assignment := [
  .literal 7 0,.literal 10050 1,.literal 10051 2,
  .add 10020 100 7,.add 10021 102 7,
  .add 10022 10020 10050,.sub 10023 10020 10050,.mul 10024 10000 10051,
  .mul 10025 10024 10022,.mul 10026 10024 10020,
  .add 10030 10003 7,.add 10031 10030 10025,.add 10032 10031 10026,
  .add 10033 10032 10026,.add 10034 10033 10026,
  .add 10035 10030 10026,
  .add 2600 10000 7,.add 2601 10020 7,.add 2602 10001 7,
  .add 2603 10002 7,.add 2604 10030 7,.add 2605 10034 7]

def giantAssignments : List Assignment := [
  .literal 7 0,.add 2600 10000 7,.add 2601 10023 7,.add 2602 10035 7,
  .add 2603 10002 7,.add 2604 10031 7,.add 2605 10034 7]

def transposeAssignments : List Assignment := [
  .literal 7 0,.add 3200 10020 7,.add 3201 10000 7,.add 3202 10030 7,.add 3203 10032 7]

def laurentAssignments : List Assignment := [
  .literal 7 0,.add 3100 10000 7,.add 3101 10020 7,.add 3102 10031 7,
  .add 3103 10002 7,.add 3104 10033 7,.add 3105 10034 7]

def returnAssignments : List Assignment := [
  .literal 7 0,.add 10036 17 7,.add 0 10000 7,.add 1 10020 7,
  .add 15 10030 7,.add 16 10032 7,.add 17 10033 7,.add 18 10034 7,.add 19 10036 7]

def blockLengths (radix : ℕ) : List ℕ := [
  (program initialAssignments).length,NLABrentKungStrictCapacity.strictCapacityProgram.length,
  (program layoutAssignments).length,(NLABrentKungPowerTableProgram.powerTableProgram radix).length,
  (program giantAssignments).length,(NLABrentKungPowerTableProgram.powerTableProgram radix).length,
  (program transposeAssignments).length,NLAOrdinaryRectangularTransposeProgram.transposeProgram.length,
  (program laurentAssignments).length,(NLABrentKungLaurentTableProgram.rowTableProgram radix).length,
  (program returnAssignments).length,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum

def call (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))

def block (radix : ℕ) : ℕ → Program
  | 0 => call radix 0 1 (program initialAssignments)
  | 1 => call radix 1 2 NLABrentKungStrictCapacity.strictCapacityProgram
  | 2 => call radix 2 3 (program layoutAssignments)
  | 3 => call radix 3 4 (NLABrentKungPowerTableProgram.powerTableProgram radix)
  | 4 => call radix 4 5 (program giantAssignments)
  | 5 => call radix 5 6 (NLABrentKungPowerTableProgram.powerTableProgram radix)
  | 6 => call radix 6 7 (program transposeAssignments)
  | 7 => call radix 7 8 NLAOrdinaryRectangularTransposeProgram.transposeProgram
  | 8 => call radix 8 9 (program laurentAssignments)
  | 9 => call radix 9 10 (NLABrentKungLaurentTableProgram.rowTableProgram radix)
  | 10 => call radix 10 11 (program returnAssignments)
  | _ => [.halt]

def familiesProgram (radix : ℕ) : Program := (List.range 12).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 12).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 12).drop (b+1)).flatMap (block radix)

def callResult (radix b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address radix b) s) (address radix next)

def prepared (radix b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  callResult radix b next (run args {s with pc := 0})

def side (e : ℕ) : ℕ := 2^Nat.clog 4 (e+1)
def stride (e : ℕ) : ℕ := 2*e
def babyBase (e B : ℕ) : ℕ := B
def giantBase (e B : ℕ) : ℕ := B+stride e*(side e+1)
def transposeBase (e B : ℕ) : ℕ := giantBase e B+stride e*side e
def laurentBase (e B : ℕ) : ℕ := transposeBase e B+stride e*side e
def workBase (e B : ℕ) : ℕ := laurentBase e B+stride e*side e
def giantGeneratorBase (e B : ℕ) : ℕ := B+stride e*side e
def workspaceEnd (radix e B : ℕ) : ℕ := NLABrentKungRawLaurentRowArena.arenaEnd radix e (workBase e B)

def familiesClock (radix e : ℕ) : ℕ := 4*Nat.clog 4 (e+1)+
  NLABrentKungPowerTableProgram.tableClock radix e (side e)+
  NLABrentKungPowerTableProgram.tableClock radix e (side e-1)+
  NLAOrdinaryRectangularTransposeProgram.transposeClock (side e) e+
  NLABrentKungLaurentTableProgram.tableClock radix e (side e)+70

theorem block_length (radix b : ℕ) (hb : b<12) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (radix b : ℕ) (hb : b<12) :
    familiesProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;> simp [familiesProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b<12) :
    (beforeBlocks radix b).length=address radix b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (radix b next : ℕ) (kernel : Program) (hb : b<12)
    (hBlock : block radix b=call radix b next kernel) :
    familiesProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (.copy 0 0 (address radix next)) := by
  rw [root_split radix b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b hb]

theorem execute_call (radix b next : ℕ) (kernel : Program) (hb : b<12)
    (hBlock : block radix b=call radix b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc := 0}=some result) (hh : Halted kernel result) :
    execute (familiesProgram radix) (ticks+1) initial=some (callResult radix b next result) := by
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
    NLAToomDFSController.copy_self_execute (familiesProgram radix)
      (relocateState (beforeBlocks radix b).length result) (address radix next) hFetch

theorem root_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 11) :
    Halted (familiesProgram radix) s := by
  change (familiesProgram radix)[s.pc]?=some .halt
  rw [hpc,root_split radix 11 (by decide),←beforeBlocks_length radix 11 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 11) (afterBlocks radix 11) .halt

end NLABrentKungPowerFamiliesProgram
