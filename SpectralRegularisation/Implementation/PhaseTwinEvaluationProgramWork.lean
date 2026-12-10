module

public import SpectralRegularisation.Implementation.OffsetPhaseTrialExecutionWork
public import SpectralRegularisation.Implementation.MultipointAllocationResultWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseTwinEvaluationProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def pAssignments (k : ℕ) : List Assignment := [
  .literal 40220 0,.literal 40221 2,.literal 40226 4,.literal 40222 (134*k+24),
  .add 0 40200 40220,.add 1 40202 40220,.add 15 40203 40220,
  .add 16 40205 40220,.add 17 40206 40220]

def qAssignments : List Assignment := [
  .add 40210 2636 40220,.add 40223 40200 2605,.add 40223 40223 40221,
  .mul 40223 40222 40223,.add 40211 2616 40223,
  .add 0 40201 40220,.add 1 40202 40220,.add 15 40204 40220,
  .add 16 40205 40220,.add 17 40211 40220]

def trialAssignments : List Assignment := [
  .add 40212 2636 40220,.add 40223 40201 2605,.add 40223 40223 40221,
  .mul 40223 40222 40223,.add 40213 2616 40223,
  .mul 40224 40202 40226,.add 40214 40213 40224,
  .add 39000 40202 40220,.add 39001 40207 40220,.add 39002 40210 40220,
  .add 39003 40212 40220,.add 39004 40214 40220,.add 39005 40213 40220]

def blockLengths (k : ℕ) : List ℕ := [10,
  (NLAPolynomialMultipointProgram.rootProgram k).length,11,
  (NLAPolynomialMultipointProgram.rootProgram k).length,14,1,170]

def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum

def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))

def block (k : ℕ) : ℕ → Program
  | 0 => call k 0 1 (program (pAssignments k))
  | 1 => call k 1 2 (NLAPolynomialMultipointProgram.rootProgram k)
  | 2 => call k 2 3 (program qAssignments)
  | 3 => call k 3 4 (NLAPolynomialMultipointProgram.rootProgram k)
  | 4 => call k 4 5 (program trialAssignments)
  | 5 => [.copy 31 44 (address k 6)]
  | 6 => NLAPhaseOffsetTrialProgram.evaluatedProgram.map (relocateInstruction (address k 6) .halt)
  | _ => []

def twinProgram (k : ℕ) : Program := (List.range 7).flatMap (block k)

def beforeBlocks (k b : ℕ) : Program := ((List.range 7).take b).flatMap (block k)

def afterBlocks (k b : ℕ) : Program := ((List.range 7).drop (b+1)).flatMap (block k)

def callResult (k next : ℕ) (s : MachineState) : MachineState := {s with pc:=address k next}

def wholeClock (k N Q m M : ℕ) : ℕ :=
  NLAPolynomialMultipointExecution.multipointClock k N m+
    NLAPolynomialMultipointExecution.multipointClock k Q m+38+
      NLAPhaseOffsetTrialProgram.evaluatedClock M m

theorem assignments_lengths (k : ℕ) :
    (pAssignments k).length=9 ∧ qAssignments.length=10 ∧ trialAssignments.length=13 := by exact ⟨rfl,rfl,rfl⟩

theorem block_length (k b : ℕ) (hb : b<7) :
    (block k b).length=(blockLengths k).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths,NLANaturalIndexCode.program_length,pAssignments,qAssignments,
    trialAssignments,NLAPhaseOffsetTrialProgram.evaluatedProgram_length]

theorem program_split (k b : ℕ) (hb : b<7) :
    twinProgram k=beforeBlocks k b++block k b++afterBlocks k b := by
  interval_cases b <;> simp [twinProgram,beforeBlocks,afterBlocks,List.range_succ,List.flatMap_append,List.append_assoc]

theorem beforeBlocks_length (k b : ℕ) (hb : b<7) :
    (beforeBlocks k b).length=address k b := by
  interval_cases b <;> simp [beforeBlocks,address,blockLengths,List.range_succ,block,call,
    NLANaturalIndexCode.program_length,pAssignments,qAssignments,trialAssignments,
    NLAPhaseOffsetTrialProgram.evaluatedProgram_length] <;> omega

theorem program_length (k : ℕ) :
    (twinProgram k).length=2*(NLAPolynomialMultipointProgram.rootProgram k).length+206 := by
  simp [twinProgram,List.range_succ,block,call,NLANaturalIndexCode.program_length,pAssignments,qAssignments,
    trialAssignments,NLAPhaseOffsetTrialProgram.evaluatedProgram_length]
  omega

theorem program_at_call (k b next : ℕ) (kernel : Program) (hb : b<7)
    (hBlock : block k b=call k b next kernel) :
    twinProgram k=embedProgram (beforeBlocks k b) kernel (afterBlocks k b)
      (.copy 0 0 (address k next)) := by
  rw [program_split k b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length k b hb]

theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b<7)
    (hBlock : block k b=call k b next kernel) (s result : MachineState)
    (hp : s.pc=address k b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc:=0}=some result) (hh : Halted kernel result) :
    execute (twinProgram k) (ticks+1) s=some (callResult k next result) := by
  have hstart : relocateState (beforeBlocks k b).length {s with pc:=0}=s := by
    cases s;simp_all only [relocateState,beforeBlocks_length k b hb,Nat.add_zero]
  have hc:=embedProgram_execute (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) ticks {s with pc:=0} result he
  rw [hstart,←program_at_call k b next kernel hb hBlock] at hc
  have hs:=embedProgram_halt_target (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) result hh
  rw [←program_at_call k b next kernel hb hBlock] at hs
  change (twinProgram k)[(beforeBlocks k b).length+result.pc]?=some (.copy 0 0 (address k next)) at hs
  rw [execute_add,hc,Option.bind_some]
  simp [execute,step,hs,callResult,relocateState]

theorem as_trial_embed (k : ℕ) : twinProgram k=
    embedProgram (beforeBlocks k 6) NLAPhaseOffsetTrialProgram.evaluatedProgram [] .halt := by
  rw [program_split k 6 (by decide)]
  simp [block,afterBlocks,List.range_succ,embedProgram,beforeBlocks_length k 6 (by decide)]

end NLAPhaseTwinEvaluationProgram
