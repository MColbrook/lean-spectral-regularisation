module

public import SpectralRegularisation.Implementation.NaturalIndexSSAWork
public import SpectralRegularisation.Implementation.ToomRadixCapacityWork
public import SpectralRegularisation.Implementation.PolynomialPadCopyWork
public import SpectralRegularisation.Implementation.QuotientProductDFSProgramWork
public import SpectralRegularisation.Implementation.QuotientProductCopyOrSameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductWrapperProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
 .literal 76090 0,.literal 76091 1,.literal 76092 2,.literal 76093 4,.literal 76094 2048,
 .add 76000 0 76090,.add 76001 15 76090,.add 76002 16 76090,.add 76003 17 76090,
 .mul 76004 76000 76093,.add 76004 76003 76004,.add 1004 76000 76090]

def layoutAssignments : List Assignment := [
 .add 76005 65 76090,.add 76006 64 76090,.mul 76011 76006 76092,
 .add 76007 76004 76011,.mul 76011 76006 76093,.add 76008 76004 76011]

def padAssignments (input output : ℕ) : List Assignment := [
 .add 0 76006 76090,.add 1 76000 76090,.add 16 input 76090,.add 17 output 76090]

def dfsAssignments : List Assignment := [
 .add 73100 76005 76090,.add 73102 76008 76090,
 .add 73104 76004 76090,.add 73105 76007 76090]

def copyAssignments : List Assignment := [
 .mul 0 76000 76092,.add 16 76008 76090,.add 17 76003 76090,.add 20 76091 76090]

def returnAssignments : List Assignment := [
 .mul 0 76000 76092,.add 15 76003 76090,
 .mul 76011 76000 76094,.mul 76012 76000 76093,.add 16 76003 76012,
 .add 16 16 76011,.add 17 16 76090,.add 18 16 76090]

def blockLengths : List ℕ := [
 (program setupAssignments).length,1,(NLAToomRadixCapacity.capacityProgram 2).length,
 (program layoutAssignments).length,(program (padAssignments 76001 76004)).length,
 NLAPolynomialPadCopy.padCopyProgram.length,(program (padAssignments 76002 76007)).length,
 NLAPolynomialPadCopy.padCopyProgram.length,(program dfsAssignments).length,
 NLAQuotientProductDFSProgram.dfsProgram.length,(program copyAssignments).length,
 NLAQuotientProductCopyOrSame.code.length,(program returnAssignments).length,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum
def call (b next : ℕ) (kernel : Program) : Program :=
 kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))
def block : ℕ → Program
 | 0 => call 0 1 (program setupAssignments)
 | 1 => [.indexBranchLT 76000 76091 (address 12) (address 2)]
 | 2 => call 2 3 (NLAToomRadixCapacity.capacityProgram 2)
 | 3 => call 3 4 (program layoutAssignments)
 | 4 => call 4 5 (program (padAssignments 76001 76004))
 | 5 => call 5 6 NLAPolynomialPadCopy.padCopyProgram
 | 6 => call 6 7 (program (padAssignments 76002 76007))
 | 7 => call 7 8 NLAPolynomialPadCopy.padCopyProgram
 | 8 => call 8 9 (program dfsAssignments)
 | 9 => call 9 10 NLAQuotientProductDFSProgram.dfsProgram
 | 10 => call 10 11 (program copyAssignments)
 | 11 => call 11 12 NLAQuotientProductCopyOrSame.code
 | 12 => call 12 13 (program returnAssignments)
 | _ => [.halt]
def wrapperProgram : Program := (List.range 14).flatMap block
def beforeBlocks (b : ℕ) : Program := ((List.range 14).take b).flatMap block
def afterBlocks (b : ℕ) : Program := ((List.range 14).drop (b+1)).flatMap block

theorem block_length (b : ℕ) (hb : b<14) : (block b).length=blockLengths.getD b 0 := by
 interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (b : ℕ) (hb : b<14) :
    wrapperProgram=beforeBlocks b++block b++afterBlocks b := by
 interval_cases b <;> simp [wrapperProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<14) : (beforeBlocks b).length=address b := by
 have hLengths : (List.range 14).map (fun i=>(block i).length)=blockLengths := by
  simp [List.range_succ,block,call,blockLengths]
 unfold beforeBlocks address
 rw [List.length_flatMap,List.map_take,hLengths]

end NLAQuotientProductWrapperProgram
