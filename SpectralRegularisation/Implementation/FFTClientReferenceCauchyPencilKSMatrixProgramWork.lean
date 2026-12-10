module

/- Attributed higher-client port of ReferenceCauchyPencilKSMatrixProgramWork; original
guarded source SHA256 75bbba6e0ed164eeaf7090fc47cd474855fcd3691de1c3c2626971e08a3d2da3.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilKTableRootWork
public import SpectralRegularisation.Implementation.FFTClientBatchIdentityMinusCallerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilKSMatrixProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def batchAssignments : List Assignment := [
  .literal 48190 0,.add 48100 16 48190,
  .add 47800 0 48190,.add 47801 1 48190,
  .add 47802 15 48190,.add 47803 17 48190]

def returnAssignments : List Assignment := [.add 16 48100 48190]

def blockLengths (radix : ℕ) : List ℕ := [
  (NLAFFTClientReferenceCauchyPencilKTableProgram.kTableProgram radix).length,
  (program batchAssignments).length,NLAFFTClientBatchIdentityMinusProgram.batchProgram.length,
  (program returnAssignments).length,1]

def address (radix b : ℕ) : ℕ:=((blockLengths radix).take b).sum

def call (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))

def block (radix : ℕ) : ℕ→Program
  | 0 => call radix 0 1 (NLAFFTClientReferenceCauchyPencilKTableProgram.kTableProgram radix)
  | 1 => call radix 1 2 (program batchAssignments)
  | 2 => call radix 2 3 NLAFFTClientBatchIdentityMinusProgram.batchProgram
  | 3 => call radix 3 4 (program returnAssignments)
  | _ => [.halt]

def matrixProgram (radix : ℕ) : Program:=(List.range 5).flatMap (block radix)

def beforeBlocks (radix b : ℕ) : Program:=((List.range 5).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program:=((List.range 5).drop (b+1)).flatMap (block radix)

def clock (radix n k : ℕ) : ℕ:=
  NLAFFTClientReferenceCauchyPencilKTableProgram.clock radix n k+
    NLAFFTClientBatchIdentityMinusProgram.clock (NLAReferenceCauchyPencilLayout.samples n) k+11

theorem block_length (radix b : ℕ) (hb : b < 5) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem program_split (radix b : ℕ) (hb : b < 5) :
    matrixProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;>
    simp [matrixProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b < 5) :
    (beforeBlocks radix b).length=address radix b := by
  have hLengths : (List.range 5).map (fun i => (block radix i).length)=blockLengths radix := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

end NLAFFTClientReferenceCauchyPencilKSMatrixProgram
