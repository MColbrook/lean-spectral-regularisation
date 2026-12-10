module

/- Attributed higher-client port of ReferenceCauchyPencilValuesProgramWork; original guarded
source SHA256 1aa8748fbfde2e64a1bcdc779ace57060ccbc7805c659b72a60f9961517e6d92. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKSMatrixProgramWork
public import SpectralRegularisation.Implementation.ReferenceCauchyPencilDeterminantSweepRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilValuesProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def sweepAssignments : List Assignment := [
  .literal 48790 0,.literal 48791 1,.literal 48792 2,
  .mul 48700 0 48792,.add 48701 0 48791,.mul 48702 1 1,
  .mul 48703 48701 48702,.mul 48703 48703 48792,
  .add 43403 15 48703,.add 43400 0 48790,.add 43401 1 48790,
  .add 43402 15 48790,.add 43404 17 48790,.add 43405 17 48700,
  .add 48704 17 48790,.add 48705 43405 48790,
  .add 48706 0 48790,.add 48707 1 48790,
  .mul 48709 48702 48792,.add 48710 48705 48709,.add 48711 48704 48700]

def returnAssignments : List Assignment := [
  .add 0 48706 48790,.add 1 48707 48790,.add 15 48704 48790,
  .add 16 48711 48790,.add 17 48710 48790,.add 18 48710 48790]

def blockLengths (radix : ℕ) : List ℕ := [
  (NLAFFTClientReferenceCauchyPencilKSMatrixProgram.matrixProgram radix).length,
  (program sweepAssignments).length,NLAReferenceCauchyPencilDeterminantSweep.sweepProgram.length,
  (program returnAssignments).length,1]

def address (radix b : ℕ) : ℕ:=((blockLengths radix).take b).sum

def call (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))

def block (radix : ℕ) : ℕ→Program
  | 0 => call radix 0 1 (NLAFFTClientReferenceCauchyPencilKSMatrixProgram.matrixProgram radix)
  | 1 => call radix 1 2 (program sweepAssignments)
  | 2 => call radix 2 3 NLAReferenceCauchyPencilDeterminantSweep.sweepProgram
  | 3 => call radix 3 4 (program returnAssignments)
  | _ => [.halt]

def valuesProgram (radix : ℕ) : Program:=(List.range 5).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program:=((List.range 5).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program:=((List.range 5).drop (b+1)).flatMap (block radix)

def clock (radix n k : ℕ) : ℕ:=
  NLAFFTClientReferenceCauchyPencilKSMatrixProgram.clock radix n k+
    NLAReferenceCauchyPencilLayout.samples n*(NLAExactPivotDeterminantDraft.clock k+31)+39

theorem block_length (radix b : ℕ) (hb : b < 5) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem program_split (radix b : ℕ) (hb : b < 5) :
    valuesProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;>
    simp [valuesProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b < 5) :
    (beforeBlocks radix b).length=address radix b := by
  have hLengths : (List.range 5).map (fun i => (block radix i).length)=blockLengths radix := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

end NLAFFTClientReferenceCauchyPencilValuesProgram
