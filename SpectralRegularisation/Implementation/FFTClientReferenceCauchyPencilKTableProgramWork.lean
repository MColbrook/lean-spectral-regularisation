module

/- Attributed higher-client port of ReferenceCauchyPencilKTableProgramWork; original guarded
source SHA256 fa9cfc89978ff02034d453f10ae5a781e63fe9e75c546d80d449b2798bc452b3. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientOrdinaryRectangularProductCallerWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTableCallerWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilScalarEntryCallerWork
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyEvaluationCallerWork
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyNumeratorCallerWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialWeightedTreeExecutionWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointWork
public import SpectralRegularisation.Implementation.QuotientProductClientBackendWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilKTableProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def productAssignments : List Assignment := [
  .literal 47690 0,.add 47000 47601 47690,.add 47001 47600 47690,
  .add 47002 47603 47690,.add 47003 47604 47690,.add 47004 47606 47690]

def tableAssignments : List Assignment := [
  .add 43600 47600 47690,.add 43601 47601 47690,.add 43604 47602 47690,
  .add 43605 47606 47690,.add 43606 47605 47690,
  .add 43607 16 47690,.add 47607 16 47690]

def blockLengths (radix : ℕ) : List ℕ := [
  (program productAssignments).length,
  NLAFFTClientOrdinaryRectangularProductProgram.matrixProgram.length,
  (program tableAssignments).length,
  (NLAFFTClientReferenceCauchyPencilTableProgram.tableProgram radix).length,1]

def address (radix b : ℕ) : ℕ:=((blockLengths radix).take b).sum

def call (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))

def block (radix : ℕ) : ℕ→Program
  | 0 => call radix 0 1 (program productAssignments)
  | 1 => call radix 1 2 NLAFFTClientOrdinaryRectangularProductProgram.matrixProgram
  | 2 => call radix 2 3 (program tableAssignments)
  | 3 => call radix 3 4 (NLAFFTClientReferenceCauchyPencilTableProgram.tableProgram radix)
  | _ => [.halt]

def kTableProgram (radix : ℕ) : Program:=(List.range 5).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program:=((List.range 5).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program:=((List.range 5).drop (b+1)).flatMap (block radix)

def clock (radix n k : ℕ) : ℕ:=
  NLAFFTClientOrdinaryRectangularProductProgram.clock n k+
    NLAFFTClientReferenceCauchyPencilTableProgram.clock radix n k+17

theorem block_length (radix b : ℕ) (hb : b < 5) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem program_split (radix b : ℕ) (hb : b < 5) :
    kTableProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;>
    simp [kTableProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b < 5) :
    (beforeBlocks radix b).length=address radix b := by
  have hLengths : (List.range 5).map (fun i => (block radix i).length)=blockLengths radix := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

end NLAFFTClientReferenceCauchyPencilKTableProgram
