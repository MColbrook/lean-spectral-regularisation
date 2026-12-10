module

public import SpectralRegularisation.Implementation.PolynomialFullGcdRawContinuationExecutionWork

@[expose] public section

/-! A single finite outer-GCD controller. Each positive round probes the
half-pair and then recomputes the closed continuation from the same saved raw
pair at the new frontier. Both computations are executed and charged. The
global transform is composed by the actual matrix-join program. Execution,
the canonical-prefix invariant and the uniform clock are separate proofs. -/
noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialFullGcdOuterProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialFirstReturn (sequence)

def initialAssignments : List Assignment := [
  .literal 15040 0,.literal 15041 1,.literal 15042 2,.literal 15043 8,
  .add 15001 2000 2001,.mul 15000 15001 15042,
  .add 15004 2004 15040,.literal 15005 1,
  .add 15010 2000 15040,.add 15011 2001 15040,
  .add 15012 2002 15040,.add 15013 2003 15040,
  .add 15014 2004 15043,.add 1400 2004 15040]

def initialReals : Program := [.literal 64 1 1,.literal 65 0 2,.halt]

def probeAssignments : List Assignment := [
  .add 2000 15010 15040,.add 2001 15011 15040,
  .add 2002 15012 15040,.add 2003 15013 15040,.add 2004 15014 15040]

def probeCacheAssignments : List Assignment := [
  .add 15020 0 15040,.add 15021 15 15040,.add 15022 1 15040,
  .add 15024 18 15040,.add 15025 19 15040,.add 15014 17 15040]

def nonbaseCacheAssignments : List Assignment := [
  .add 15010 0 15040,.add 15011 1 15040,
  .add 15012 15 15040,.add 15013 16 15040,
  .add 15024 18 15040,.add 15025 19 15040,.add 15014 17 15040]

def baseWeightSetup : Program := [.copy 32 48 1,.copy 33 49 2,.halt]

def joinAssignments : List Assignment := [
  .add 1500 15000 15040,.literal 1600 0,.add 1601 15014 15040,
  .add 1608 15024 15040,.add 1609 15025 15040,
  .add 1522 15004 15040,.add 1523 15005 15040]

def joinCacheAssignments : List Assignment := [
  .add 15004 1608 15040,.add 15005 1609 15040,.add 15014 1601 15040]

def returnAssignments : List Assignment := [
  .add 0 15020 15040,.literal 1 0,.add 15 15021 15040,
  .add 16 15004 15040,.add 17 15005 15040,.add 18 15014 15040]

def blockLengths (power : ℕ) : List ℕ := [
  (program initialAssignments).length,initialReals.length,
  NLAPolynomialTransformScalarWriter.identityProgram.length,
  (program probeAssignments).length,
  (NLAPolynomialFullGcdHalfRoundProgram.halfRoundProgram power).length,
  (program probeCacheAssignments).length,1,(program probeAssignments).length,
  (NLAPolynomialFullGcdRawContinuationProgram.continuedProgram power).length,
  (program nonbaseCacheAssignments).length,baseWeightSetup.length,
  NLAPolynomialFullGcdWeightProgram.globalProductProgram.length,
  (program joinAssignments).length,
  (NLAPolynomialMatrixJoin.joinProgram (2^power)).length,
  (program joinCacheAssignments).length,1,(program returnAssignments).length,1]

def address (power b : ℕ) : ℕ := ((blockLengths power).take b).sum

def call (power b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address power b) (.copy 0 0 (address power next)))

def block (power : ℕ) : ℕ → Program
  | 0 => call power 0 1 (program initialAssignments)
  | 1 => call power 1 2 initialReals
  | 2 => call power 2 3 NLAPolynomialTransformScalarWriter.identityProgram
  | 3 => call power 3 4 (program probeAssignments)
  | 4 => call power 4 5 (NLAPolynomialFullGcdHalfRoundProgram.halfRoundProgram power)
  | 5 => call power 5 6 (program probeCacheAssignments)
  | 6 => [.indexBranchLT 15040 15022 (address power 7) (address power 10)]
  | 7 => call power 7 8 (program probeAssignments)
  | 8 => call power 8 9 (NLAPolynomialFullGcdRawContinuationProgram.continuedProgram power)
  | 9 => call power 9 12 (program nonbaseCacheAssignments)
  | 10 => call power 10 11 baseWeightSetup
  | 11 => call power 11 12 NLAPolynomialFullGcdWeightProgram.globalProductProgram
  | 12 => call power 12 13 (program joinAssignments)
  | 13 => call power 13 14 (NLAPolynomialMatrixJoin.joinProgram (2^power))
  | 14 => call power 14 15 (program joinCacheAssignments)
  | 15 => [.indexBranchLT 15040 15022 (address power 3) (address power 16)]
  | 16 => call power 16 17 (program returnAssignments)
  | _ => [.halt]

def rootProgram (power : ℕ) : Program := (List.range 18).flatMap (block power)

def beforeBlocks (power b : ℕ) : Program := ((List.range 18).take b).flatMap (block power)

def afterBlocks (power b : ℕ) : Program := ((List.range 18).drop (b+1)).flatMap (block power)

theorem block_length (power b : ℕ) (hb : b < 18) :
    (block power b).length = (blockLengths power).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (power b : ℕ) (hb : b < 18) :
    rootProgram power = beforeBlocks power b ++ block power b ++ afterBlocks power b := by
  have hr : b < (List.range 18).length := by simpa using hb
  have h := congrArg (List.flatMap (block power)) (List.take_append_drop b (List.range 18)).symm
  rw [List.drop_eq_getElem_cons hr] at h
  simpa only [rootProgram,beforeBlocks,afterBlocks,List.flatMap_append,List.flatMap_cons,
    List.getElem_range,List.append_assoc] using h

theorem beforeBlocks_length (power b : ℕ) (hb : b ≤ 18) :
    (beforeBlocks power b).length = address power b := by
  induction b with
  | zero => simp [beforeBlocks,address]
  | succ b ih =>
    have hb' : b < 18 := by omega
    have hr : b < (List.range 18).length := by simpa using hb'
    have hl : b < (blockLengths power).length := by simpa [blockLengths] using hb'
    have prev := ih (by omega)
    have len := block_length power b hb'
    simp only [beforeBlocks,List.take_succ_eq_append_getElem hr,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,List.getElem_range]
    change (beforeBlocks power b).length+(block power b).length = address power (b+1)
    rw [prev,len]
    change ((blockLengths power).take b).sum+(blockLengths power).getD b 0 =
      ((blockLengths power).take (b+1)).sum
    rw [List.take_succ_eq_append_getElem hl,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,
      List.getD_eq_getElem (blockLengths power) 0 hl]

theorem block_instruction (power b j : ℕ) (hb : b < 18) (hj : j < (block power b).length) :
    (rootProgram power)[address power b+j]? = (block power b)[j]? := by
  rw [root_split power b hb]
  have h := NLAPolynomialRowProductMachine.getElem_middle
    (beforeBlocks power b) (block power b) (afterBlocks power b) j hj
  simpa only [beforeBlocks_length power b (by omega)] using h

theorem root_as_call (power b next : ℕ) (kernel : Program) (hb : b < 18)
    (hBlock : block power b = call power b next kernel) :
    rootProgram power = embedProgram (beforeBlocks power b) kernel (afterBlocks power b)
      (.copy 0 0 (address power next)) := by
  rw [root_split power b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length power b (by omega)]

def callResult (power b next : ℕ) (result : MachineState) : MachineState :=
  {relocateState (address power b) result with pc := address power next}

theorem execute_call (power b next : ℕ) (kernel : Program) (hb : b < 18)
    (hBlock : block power b = call power b next kernel) (s result : MachineState)
    (hpc : s.pc = address power b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc := 0} = some result) (hh : Halted kernel result) :
    execute (rootProgram power) (ticks+1) s = some (callResult power b next result) := by
  have hs : relocateState (beforeBlocks power b).length {s with pc := 0} = s := by
    rw [beforeBlocks_length power b (by omega)]
    change {s with pc := address power b+0} = s
    rw [Nat.add_zero,←hpc]
  have hExec := embedProgram_execute (beforeBlocks power b) kernel (afterBlocks power b)
    (.copy 0 0 (address power next)) ticks {s with pc := 0} result he
  rw [hs,←root_as_call power b next kernel hb hBlock] at hExec
  have hFetch := embedProgram_halt_target (beforeBlocks power b) kernel (afterBlocks power b)
    (.copy 0 0 (address power next)) result hh
  rw [←root_as_call power b next kernel hb hBlock,beforeBlocks_length power b (by omega)] at hFetch
  rw [beforeBlocks_length power b (by omega)] at hExec
  have jump : execute (rootProgram power) 1 (relocateState (address power b) result) =
      some (callResult power b next result) := by
    simp [execute,step,hFetch,callResult]
  exact NLAScalarTrialSelector.execute_trans _ ticks 1 s _ _ hExec jump

theorem branch_execute (power : ℕ) (s : MachineState) (hpc : s.pc = address power 6)
    (hZero : s.indices 15040=0) :
    execute (rootProgram power) 1 s = some
      {s with pc:=if 0 < s.indices 15022 then address power 7 else address power 10} := by
  have h:=block_instruction power 6 0 (by decide) (by simp [block])
  simp only [block,List.getElem?_cons_zero,Nat.add_zero] at h
  simp [execute,step,hpc,h,hZero]

theorem repeat_execute (power : ℕ) (s : MachineState) (hpc : s.pc = address power 15)
    (hZero : s.indices 15040=0) :
    execute (rootProgram power) 1 s = some
      {s with pc:=if 0 < s.indices 15022 then address power 3 else address power 16} := by
  have h:=block_instruction power 15 0 (by decide) (by simp [block])
  simp only [block,List.getElem?_cons_zero,Nat.add_zero] at h
  simp [execute,step,hpc,h,hZero]

theorem root_halted (power : ℕ) (s : MachineState) (hpc : s.pc=address power 17) :
    Halted (rootProgram power) s := by
  have h:=block_instruction power 17 0 (by decide) (by simp [block])
  simpa only [Halted,hpc,Nat.add_zero,block,List.getElem?_cons_zero] using h

end NLAPolynomialFullGcdOuterProgram
end
