module

/- Attributed higher-client port of ReferenceCauchyPencilInterpolationProgramWork; original
guarded source SHA256 d75ea49f6f584d9b21315130b049758dbe4ca9e34159542e0c5499e8d31eefb1.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilValuesProgramWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialInterpolationExecutionWork
public import SpectralRegularisation.Implementation.PolynomialPadCopyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilInterpolationProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def reserveAssignments : List Assignment := [
  .literal 49190 0,.literal 49191 1,.literal 49192 2,
  .add 49100 47606 49190,.add 49101 47600 49190,.add 49102 47601 49190,
  .add 49103 49101 49191,.mul 49104 49103 49192,
  .add 49105 49100 49104,.add 47606 49105 49190]

def nodeAssignments : List Assignment := [
  .add 49106 15 49190,.add 49107 17 49190,.add 49108 49107 49104,
  .add 0 49103 49190,.add 16 49107 49190]

def interpolationAssignments : List Assignment := [
  .add 0 49103 49190,.add 15 49107 49190,
  .add 16 49106 49190,.add 17 49108 49190]

def copyAssignments : List Assignment := [
  .add 49109 3116 49190,.add 0 49103 49190,.add 1 49103 49190,
  .add 16 3116 49190,.add 17 49100 49190]

def returnAssignments : List Assignment := [
  .add 0 49103 49190,.add 1 49102 49190,.add 15 49100 49190,
  .add 16 49105 49190,.add 17 49105 49190,.add 18 49105 49190]

def blockLengths (radix : ℕ) : List ℕ := [
  (program reserveAssignments).length,
  (NLAFFTClientReferenceCauchyPencilValuesProgram.valuesProgram radix).length,
  (program nodeAssignments).length,NLAScalarCauchyExternalNodeTable.nodeProgram.length,
  (program interpolationAssignments).length,
  (NLAFFTClientPolynomialInterpolationProgram.rootProgram radix).length,
  (program copyAssignments).length,NLAPolynomialPadCopy.padCopyProgram.length,
  (program returnAssignments).length,1]

def address (radix b : ℕ) : ℕ:=((blockLengths radix).take b).sum

def call (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))

def block (radix : ℕ) : ℕ→Program
  | 0 => call radix 0 1 (program reserveAssignments)
  | 1 => call radix 1 2 (NLAFFTClientReferenceCauchyPencilValuesProgram.valuesProgram radix)
  | 2 => call radix 2 3 (program nodeAssignments)
  | 3 => call radix 3 4 NLAScalarCauchyExternalNodeTable.nodeProgram
  | 4 => call radix 4 5 (program interpolationAssignments)
  | 5 => call radix 5 6 (NLAFFTClientPolynomialInterpolationProgram.rootProgram radix)
  | 6 => call radix 6 7 (program copyAssignments)
  | 7 => call radix 7 8 NLAPolynomialPadCopy.padCopyProgram
  | 8 => call radix 8 9 (program returnAssignments)
  | _ => [.halt]

def interpolationProgram (radix : ℕ) : Program:=(List.range 10).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program:=((List.range 10).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program:=((List.range 10).drop (b+1)).flatMap (block radix)

def clock (radix n k : ℕ) : ℕ:=
  NLAFFTClientReferenceCauchyPencilValuesProgram.clock radix n k+
    NLAFFTClientPolynomialInterpolationExecution.interpolationClock radix
      (NLAReferenceCauchyPencilLayout.samples n)+28*NLAReferenceCauchyPencilLayout.samples n+73

theorem block_length (radix b : ℕ) (hb : b < 10) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem program_split (radix b : ℕ) (hb : b < 10) :
    interpolationProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;>
    simp [interpolationProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b < 10) :
    (beforeBlocks radix b).length=address radix b := by
  have hLengths : (List.range 10).map (fun i => (block radix i).length)=blockLengths radix := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

end NLAFFTClientReferenceCauchyPencilInterpolationProgram
