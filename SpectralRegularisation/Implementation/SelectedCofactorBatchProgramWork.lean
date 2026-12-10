module

public import SpectralRegularisation.Implementation.AdjugateVectorCallerWork
public import SpectralRegularisation.Implementation.StridedRowCopyExecutionWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchLayoutWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def layoutAssignments : List Assignment := [
  .literal 56090 0,.literal 56091 1,.literal 56092 2,.literal 56093 4,
  .mul 56010 56000 56092,.mul 56011 56000 56000,
  .mul 56012 56011 56092,.mul 56013 56001 56010,
  .add 56004 56003 56013,.sub 56014 56000 56091,
  .mul 56015 56014 56014,.mul 56016 56015 56093,
  .add 56005 56004 56012,.add 56005 56005 56016,
  .mul 56017 56000 56093,.add 56005 56005 56017]

def initialAssignments : List Assignment := [
  .add 56008 56002 56090,.add 56009 56003 56090,.literal 56007 0]

def vectorAssignments : List Assignment := [
  .add 0 56000 56090,.add 15 56008 56090,.add 16 56004 56090]

def copyAssignments (column : Bool) : List Assignment := [
  .add 15 (if column then 16 else 17) 56090,.add 16 56009 56090,
  .add 0 56091 56090,.add 1 56000 56090,
  .add 2 56000 56090,.add 3 56000 56090]

def advanceAssignments : List Assignment := [
  .add 56007 56007 56091,.add 56008 56008 56012,.add 56009 56009 56010]

def returnAssignments : List Assignment := [
  .add 0 56001 56090,.add 1 56000 56090,.add 15 56003 56090,
  .add 16 56004 56090,.add 17 56005 56090,.add 18 56005 56090,
  .add 19 56004 56090]

def blockLengths (column : Bool) : List ℕ := [
  (program layoutAssignments).length,(program initialAssignments).length,1,
  (program vectorAssignments).length,NLAAdjugateVectorProgram.vectorProgram.length,
  (program (copyAssignments column)).length,NLAStridedRowCopyProgram.rowCopyProgram.length,
  (program advanceAssignments).length,(program returnAssignments).length,1]

def address (column : Bool) (b : ℕ) : ℕ := ((blockLengths column).take b).sum

def call (column : Bool) (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address column b) (.copy 0 0 (address column next)))

def block (column : Bool) : ℕ→Program
  | 0 => call column 0 1 (program layoutAssignments)
  | 1 => call column 1 2 (program initialAssignments)
  | 2 => [.indexBranchLT 56007 56001 (address column 3) (address column 8)]
  | 3 => call column 3 4 (program vectorAssignments)
  | 4 => call column 4 5 NLAAdjugateVectorProgram.vectorProgram
  | 5 => call column 5 6 (program (copyAssignments column))
  | 6 => call column 6 7 NLAStridedRowCopyProgram.rowCopyProgram
  | 7 => call column 7 2 (program advanceAssignments)
  | 8 => call column 8 9 (program returnAssignments)
  | _ => [.halt]

def batchProgram (column : Bool) : Program := (List.range 10).flatMap (block column)
def beforeBlocks (column : Bool) (b : ℕ) : Program :=
  ((List.range 10).take b).flatMap (block column)
def afterBlocks (column : Bool) (b : ℕ) : Program :=
  ((List.range 10).drop (b+1)).flatMap (block column)

def roundClock (k : ℕ) : ℕ := 2000*(k+1)^5+12*k+64
def clock (count k : ℕ) : ℕ := count*roundClock k+40

theorem block_length (column : Bool) (b : ℕ) (hb : b<10) :
    (block column b).length=(blockLengths column).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem program_split (column : Bool) (b : ℕ) (hb : b<10) :
    batchProgram column=beforeBlocks column b++block column b++afterBlocks column b := by
  interval_cases b <;>
    simp [batchProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (column : Bool) (b : ℕ) (hb : b<10) :
    (beforeBlocks column b).length=address column b := by
  interval_cases b <;>
    simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

end NLASelectedCofactorBatchProgram
