module

/- Attributed higher-client port of ReferenceCauchyPencilPairProgramWork; original guarded
source SHA256 bee1b12de110eeebfbadef8ccbd59fcf52baf2181f09d2e0ea56ff296a98f5e3. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.ReferenceCauchyPencilAugmentationProgramWork
public import SpectralRegularisation.Implementation.ReferenceCauchyPencilAugmentationDataWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilCharpolyExecutionWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilInterpolationProgramWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilValuesProgramWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKSMatrixProgramWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKTableProgramWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialInterpolationExecutionWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialWeightedTreeExecutionWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointWork
public import SpectralRegularisation.Implementation.QuotientProductClientBackendWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilValuesCallerWork
public import SpectralRegularisation.Implementation.OrdinaryPolynomialDifferenceRowWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilPairProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
 .literal 50290 0,.literal 50291 1,.literal 50292 2,
 .add 50200 50100 50290,.add 50201 50101 50290,.add 50202 50102 50290,
 .add 50203 50103 50290,.add 50204 50104 50290,.add 50205 50105 50290,
 .add 50206 50106 50290,.add 50207 50107 50290,.add 50208 50108 50290,
 .add 49900 50200 50290,.add 49901 50201 50290,.add 49902 50203 50290,
 .add 49903 50204 50290,.add 49904 50205 50290,.add 49905 50206 50290,
 .add 49906 50207 50290,.add 49907 50208 50290]

def firstAssignments : List Assignment := [
 .add 50210 18 50290,.add 50216 15 50290,.add 50217 16 50290,.add 50218 17 50290,
 .add 50219 50201 50291,.add 50211 50200 50291,.mul 50212 50211 50292,
 .add 50213 50210 50212,.add 50214 50213 50212,.add 50215 50214 50212,
 .add 47600 50200 50290,.add 47601 50201 50290,.add 47602 50202 50290,
 .add 47603 50203 50290,.add 47604 50204 50290,.add 47605 50205 50290,
 .add 47606 50215 50290]

def copyPAssignments : List Assignment := [
 .add 0 50212 50290,.add 15 50215 50290,.add 16 50210 50290]

def secondAssignments : List Assignment := [
 .add 47600 50200 50290,.add 47601 50219 50290,.add 47602 50202 50290,
 .add 47603 50216 50290,.add 47604 50217 50290,.add 47605 50218 50290,
 .add 47606 50215 50290]

def copyP1Assignments : List Assignment := [
 .add 0 50212 50290,.add 15 50215 50290,.add 16 50213 50290]

def differenceAssignments : List Assignment := [
 .add 0 50212 50290,.add 15 50210 50290,.add 16 50213 50290,.add 17 50214 50290]

def returnAssignments : List Assignment := [
 .add 0 50211 50290,.add 1 50201 50290,.add 15 50210 50290,
 .add 16 50213 50290,.add 17 50214 50290,.add 18 50215 50290]

def blockLengths (radix : ℕ) : List ℕ := [
 (program setupAssignments).length,(NLAReferenceCauchyPencilAugmentationProgram.augmentationProgram 0).length,
 (program firstAssignments).length,(NLAFFTClientReferenceCauchyPencilInterpolationProgram.interpolationProgram radix).length,
 (program copyPAssignments).length,copyWordsProgram.length,
 (program secondAssignments).length,(NLAFFTClientReferenceCauchyPencilInterpolationProgram.interpolationProgram radix).length,
 (program copyP1Assignments).length,copyWordsProgram.length,
 (program differenceAssignments).length,NLARealWordSubtract.subtractProgram.length,
 (program returnAssignments).length,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum
def call (radix b next : ℕ) (kernel : Program) : Program :=
 kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))
def block (radix : ℕ) : ℕ → Program
 | 0 => call radix 0 1 (program setupAssignments)
 | 1 => call radix 1 2 (NLAReferenceCauchyPencilAugmentationProgram.augmentationProgram 0)
 | 2 => call radix 2 3 (program firstAssignments)
 | 3 => call radix 3 4 (NLAFFTClientReferenceCauchyPencilInterpolationProgram.interpolationProgram radix)
 | 4 => call radix 4 5 (program copyPAssignments)
 | 5 => call radix 5 6 copyWordsProgram
 | 6 => call radix 6 7 (program secondAssignments)
 | 7 => call radix 7 8 (NLAFFTClientReferenceCauchyPencilInterpolationProgram.interpolationProgram radix)
 | 8 => call radix 8 9 (program copyP1Assignments)
 | 9 => call radix 9 10 copyWordsProgram
 | 10 => call radix 10 11 (program differenceAssignments)
 | 11 => call radix 11 12 NLARealWordSubtract.subtractProgram
 | 12 => call radix 12 13 (program returnAssignments)
 | _ => [.halt]

def pencilProgram (radix : ℕ) : Program := (List.range 14).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 14).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 14).drop (b+1)).flatMap (block radix)

def coefficientBase (n k A : ℕ) : ℕ := NLAReferenceCauchyPencilAugmentationData.endAddress n k A
def p1Base (n B : ℕ) : ℕ := B+2*(n+1)
def qBase (n B : ℕ) : ℕ := B+4*(n+1)
def scratch (n B : ℕ) : ℕ := B+6*(n+1)
def scratchEnd (radix n k B : ℕ) : ℕ :=
 max (NLAFFTClientReferenceCauchyPencilInterpolationData.scratchEnd radix n k (scratch n B))
   (NLAFFTClientReferenceCauchyPencilInterpolationData.scratchEnd radix n (k+1) (scratch n B))
def clock (radix n k : ℕ) : ℕ :=
 NLAReferenceCauchyPencilAugmentationProgram.clock n k+
 NLAFFTClientReferenceCauchyPencilInterpolationProgram.clock radix n k+
 NLAFFTClientReferenceCauchyPencilInterpolationProgram.clock radix n (k+1)+42*(n+1)+500

theorem block_length (radix b : ℕ) (hb : b < 14) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem program_split (radix b : ℕ) (hb : b < 14) :
    pencilProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;>
    simp [pencilProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b < 14) :
    (beforeBlocks radix b).length=address radix b := by
  have hLengths : (List.range 14).map (fun i => (block radix i).length)=blockLengths radix := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

end NLAFFTClientReferenceCauchyPencilPairProgram
