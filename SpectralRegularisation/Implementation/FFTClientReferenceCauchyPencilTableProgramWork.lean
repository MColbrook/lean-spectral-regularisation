module

/- Attributed higher-client port of ReferenceCauchyPencilTableProgramWork; original guarded
source SHA256 46cfdb7deb9cf53416c40cb39463238230be9920b40c8da48c2495d1858f2f54. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilScalarEntryCallerWork

@[expose] public section

/-! Author source: one physical P0 preparation followed by a nested ordinary row/column
loop. The P0 prefix uses the actual lambda array also as two harmless scalar weights; its
numerator values are discarded, and its true P0 evaluations are copied into the stable lower
vector before the k-squared entry calls. -/
noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilTableProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def headerAssignments : List Assignment :=
  [.literal 43602 0,.literal 43603 0,.literal 43800 1,.literal 43801 0]++
    NLAFFTClientReferenceCauchyPencilScalarEntry.setupAssignments

def denominatorAssignments : List Assignment := [
  .add 42100 43600 43801,.add 42101 43604 43801,
  .add 42102 43604 43801,.add 42103 43604 43801,.add 42104 43611 43801]

def copyAssignments : List Assignment := [
  .literal 0 1,.add 1 43608 43801,.add 2 43608 43801,.add 3 43608 43801,
  .add 15 42319 43801,.add 16 43617 43801]

def rowAssignments : List Assignment := [.add 43602 43602 43800,.literal 43603 0]

def returnAssignments : List Assignment := [
  .add 0 43608 43801,.add 1 43601 43801,.add 15 43607 43801,
  .add 16 43619 43801,.add 18 17 43801]

def blockLengths (radix : ℕ) : List ℕ := [
  (program headerAssignments).length,(program denominatorAssignments).length,
  (NLAFFTClientScalarCauchyEvaluationProgram.rootProgram radix).length,(program copyAssignments).length,
  NLAStridedRowCopyProgram.rowCopyProgram.length,1,1,
  (NLAFFTClientReferenceCauchyPencilScalarEntry.scalarEntryProgram radix).length,1,
  (program rowAssignments).length,(program returnAssignments).length,1]

def address (radix b : ℕ) : ℕ:=((blockLengths radix).take b).sum

def call (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))

def block (radix : ℕ) : ℕ→Program
  | 0 => call radix 0 1 (program headerAssignments)
  | 1 => call radix 1 2 (program denominatorAssignments)
  | 2 => call radix 2 3 (NLAFFTClientScalarCauchyEvaluationProgram.rootProgram radix)
  | 3 => call radix 3 4 (program copyAssignments)
  | 4 => call radix 4 5 NLAStridedRowCopyProgram.rowCopyProgram
  | 5 => [.indexBranchLT 43602 43601 (address radix 6) (address radix 10)]
  | 6 => [.indexBranchLT 43603 43601 (address radix 7) (address radix 9)]
  | 7 => call radix 7 8 (NLAFFTClientReferenceCauchyPencilScalarEntry.scalarEntryProgram radix)
  | 8 => [.indexAdd 43603 43603 43800 (address radix 6)]
  | 9 => call radix 9 5 (program rowAssignments)
  | 10 => call radix 10 11 (program returnAssignments)
  | _ => [.halt]

def tableProgram (radix : ℕ) : Program:=(List.range 12).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program:=((List.range 12).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program:=((List.range 12).drop (b+1)).flatMap (block radix)

def clock (radix n k : ℕ) : ℕ :=
  NLAFFTClientScalarCauchyEvaluationRoot.clock radix n+12*(n+1)+89+
    k*(k*(NLAFFTClientReferenceCauchyPencilScalarEntry.clock radix n+3)+5)

theorem block_length (radix b : ℕ) (hb : b<12) :
    (block radix b).length=(blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem program_split (radix b : ℕ) (hb : b<12) :
    tableProgram radix=beforeBlocks radix b++block radix b++afterBlocks radix b := by
  interval_cases b <;> simp [tableProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (radix b : ℕ) (hb : b<12) :
    (beforeBlocks radix b).length=address radix b := by
  have hLengths : (List.range 12).map (fun i => (block radix i).length)=blockLengths radix := by
    simp [List.range_succ,block,call,blockLengths]
  unfold beforeBlocks address
  rw [List.length_flatMap,List.map_take,hLengths]

end NLAFFTClientReferenceCauchyPencilTableProgram
