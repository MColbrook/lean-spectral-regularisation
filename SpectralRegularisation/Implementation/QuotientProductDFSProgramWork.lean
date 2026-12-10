module

public import SpectralRegularisation.Implementation.QuotientProductCopyOrSameWork
public import SpectralRegularisation.Implementation.QuotientProductShapeCallerWork
public import SpectralRegularisation.Implementation.QuotientProductBaseCallerWork
public import SpectralRegularisation.Implementation.QuotientPolynomialPackingCallerWork
public import SpectralRegularisation.Implementation.QuotientPolynomialFoldCallerWork
public import SpectralRegularisation.Implementation.QuotientFFTCallerWork
public import SpectralRegularisation.Implementation.RootFFTOverlapCallerWork
public import SpectralRegularisation.Implementation.RootOrdinalDecoderRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def rootAssignments : List Assignment := [
 .literal 73090 0,.literal 73091 1,.literal 73092 2,.literal 73093 6,
 .literal 73094 256,.literal 73095 512,
 .add 73000 73100 73090,.add 73001 73102 73090,
 .add 73002 73104 73090,.add 73003 73105 73090,.add 73103 73091 73090]
def baseAssignments : List Assignment := [
 .add 71000 73101 73090,.add 71001 73104 73090,.add 71002 73105 73090,
 .add 71003 73102 73090,.add 71004 73116 73090]
def packAssignments (input output : ℕ) : List Assignment := [
 .add 66000 73107 73090,.add 66001 73108 73090,
 .add 66002 input 73090,.add 66003 output 73090]
def fftAssignments (input : ℕ) : List Assignment := [
 .add 63000 73111 73090,.add 63001 73110 73090,.add 63002 73112 73090,
 .add 63003 input 73090,.add 63004 73119 73090]
def copyAssignments (output : ℕ) : List Assignment := [
 .mul 0 73109 73110,.add 16 15 73090,.add 17 output 73090,.add 20 73091 73090]
def counterAssignments : List Assignment := [.add 73106 73090 73090]
def descendAssignments : List Assignment := [
 .mul 73103 73103 73092,.add 73103 73103 73113,
 .mul 73802 73106 73110,.mul 73802 73802 73092,
 .add 73104 73116 73802,.add 73105 73117 73802,
 .add 73100 73114 73090,.add 73102 73115 73090]
def decoderAssignments : List Assignment := [
 .add 65000 73109 73090,.add 65001 73108 73090,
 .add 65002 15 73090,.add 65003 73102 73090]
def restoreAssignments : List Assignment := [
 .add 73800 73102 73090,.add 73801 73100 73090,.add 62200 73103 73090]
def exponentAssignments : List Assignment := [
 .add 73103 62201 73090,.sub 73801 73801 73091,
 .mul 73801 73801 73092,.sub 73100 73801 62202,.add 62300 73100 73090]
def arenaAssignments : List Assignment := [
 .mul 73802 62301 73094,.sub 73102 73800 73802]
def foldAssignments : List Assignment := [
 .add 73106 1 73090,.add 67000 73091 73090,.add 67001 73110 73090,
 .add 67002 73800 73090,.mul 73802 73106 73110,.mul 73802 73802 73092,
 .add 67003 73118 73802]
def returnAssignments : List Assignment := [
 .mul 0 73101 73092,.add 15 73102 73090,.mul 73802 73101 73095,
 .add 16 73102 73802,.add 17 16 73090,.add 18 16 73090]
def storeCounterProgram : Program := [.indexToReal 0 73106 1,.write 73120 0 2,.halt]
def readCounterProgram : Program := [.read 0 73120 1,.halt]

def blockLengths : List ℕ := [
 (program rootAssignments).length,NLAQuotientProductShapeProgram.shapeProgram.length,1,
 (program baseAssignments).length,NLAQuotientProductBaseProgram.baseProgram.length,
 (program (packAssignments 73104 73116)).length,NLAQuotientPolynomialPackingProgram.packingProgram.length,
 (program (fftAssignments 73116)).length,NLAQuotientFFTActualProgram.code.length,
 (program (copyAssignments 73116)).length,NLAQuotientProductCopyOrSame.code.length,
 (program (packAssignments 73105 73117)).length,NLAQuotientPolynomialPackingProgram.packingProgram.length,
 (program (fftAssignments 73117)).length,NLAQuotientFFTActualProgram.code.length,
 (program (copyAssignments 73117)).length,NLAQuotientProductCopyOrSame.code.length,
 (program counterAssignments).length,1,storeCounterProgram.length,
 (program descendAssignments).length,
 (program (fftAssignments 73118)).length,NLAQuotientFFTActualProgram.code.length,
 (program decoderAssignments).length,NLARootFFTOverlapDecoder.decoderProgram.length,1,
 (program restoreAssignments).length,NLARootFFTIndexPrimitives.halvingProgram.length,
 (program exponentAssignments).length,NLARootFFTIndexPrimitives.powerProgram.length,
 (program arenaAssignments).length,NLAQuotientProductShapeProgram.shapeProgram.length,
 readCounterProgram.length,NLARootOrdinalDecoder.ordinalProgram.length,
 (program foldAssignments).length,NLAQuotientPolynomialFoldProgram.foldProgram.length,1,1,
 (program returnAssignments).length,1]
def address (b : ℕ) : ℕ := (blockLengths.take b).sum
def call (b next : ℕ) (kernel : Program) : Program :=
 kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))
def block : ℕ → Program
 | 0 => call 0 1 (program rootAssignments)
 | 1 => call 1 2 NLAQuotientProductShapeProgram.shapeProgram
 | 2 => [.indexBranchLT 73100 73093 (address 3) (address 5)]
 | 3 => call 3 4 (program baseAssignments)
 | 4 => call 4 25 NLAQuotientProductBaseProgram.baseProgram
 | 5 => call 5 6 (program (packAssignments 73104 73116))
 | 6 => call 6 7 NLAQuotientPolynomialPackingProgram.packingProgram
 | 7 => call 7 8 (program (fftAssignments 73116))
 | 8 => call 8 9 NLAQuotientFFTActualProgram.code
 | 9 => call 9 10 (program (copyAssignments 73116))
 | 10 => call 10 11 NLAQuotientProductCopyOrSame.code
 | 11 => call 11 12 (program (packAssignments 73105 73117))
 | 12 => call 12 13 NLAQuotientPolynomialPackingProgram.packingProgram
 | 13 => call 13 14 (program (fftAssignments 73117))
 | 14 => call 14 15 NLAQuotientFFTActualProgram.code
 | 15 => call 15 16 (program (copyAssignments 73117))
 | 16 => call 16 17 NLAQuotientProductCopyOrSame.code
 | 17 => call 17 18 (program counterAssignments)
 | 18 => [.indexBranchLT 73106 73109 (address 19) (address 21)]
 | 19 => call 19 20 storeCounterProgram
 | 20 => call 20 1 (program descendAssignments)
 | 21 => call 21 22 (program (fftAssignments 73118))
 | 22 => call 22 23 NLAQuotientFFTActualProgram.code
 | 23 => call 23 24 (program decoderAssignments)
 | 24 => call 24 25 NLARootFFTOverlapDecoder.decoderProgram
 | 25 => [.indexBranchLT 73103 73092 (address 38) (address 26)]
 | 26 => call 26 27 (program restoreAssignments)
 | 27 => call 27 28 NLARootFFTIndexPrimitives.halvingProgram
 | 28 => call 28 29 (program exponentAssignments)
 | 29 => call 29 30 NLARootFFTIndexPrimitives.powerProgram
 | 30 => call 30 31 (program arenaAssignments)
 | 31 => call 31 32 NLAQuotientProductShapeProgram.shapeProgram
 | 32 => call 32 33 readCounterProgram
 | 33 => call 33 34 NLARootOrdinalDecoder.ordinalProgram
 | 34 => call 34 35 (program foldAssignments)
 | 35 => call 35 36 NLAQuotientPolynomialFoldProgram.foldProgram
 | 36 => [.indexAdd 73106 73106 73091 (address 18)]
 | 37 => [.halt]
 | 38 => call 38 39 (program returnAssignments)
 | _ => [.halt]
def dfsProgram : Program := (List.range 40).flatMap block
def beforeBlocks (b : ℕ) : Program := ((List.range 40).take b).flatMap block
def afterBlocks (b : ℕ) : Program := ((List.range 40).drop (b+1)).flatMap block

theorem block_length (b : ℕ) (hb : b<40) : (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem program_split (b : ℕ) (hb : b<40) : dfsProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [dfsProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<40) : (beforeBlocks b).length=address b := by
  have hLengths : (List.range 40).map (fun i=>(block i).length)=blockLengths := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

end NLAQuotientProductDFSProgram
