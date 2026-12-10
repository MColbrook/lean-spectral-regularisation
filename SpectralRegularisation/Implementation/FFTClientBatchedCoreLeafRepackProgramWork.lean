module

/- Attributed source port of BatchedCoreLeafRepackProgramWork; original pinned source SHA256 fbef81135e32402b0723e3abc08535584fbf359c8e106177441f636b4a2ce753. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafRepackDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreLeafRepackProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def rootAssignments : List Assignment := [
  .literal 25030 0,.literal 25031 1,.literal 25032 2,.literal 25033 4,
  .add 25000 0 25030,.add 25001 1 25030,.add 25002 2 25030,.add 25003 3 25030,
  .add 25004 4 25030,.add 25005 5 25030,.add 25006 6 25030,.add 25007 7 25030,
  .add 25008 8 25030,.add 25009 15 25030,.add 25010 16 25030,.add 25011 17 25030,
  .add 25012 18 25030,.add 25013 19 25030,.add 25014 20 25030]

def layoutAssignments : List Assignment := [
  .mul 25040 25001 25003,.mul 25041 25002 25003,.mul 25042 25032 25004,
  .mul 25043 25040 25042,.mul 25043 25032 25043,.add 25045 25013 25030,
  .add 25046 25045 25043,.add 25047 25041 25003,.add 25047 25047 25031,
  .mul 25048 25047 25004,.mul 25048 25033 25048,.add 25049 25046 25048]

def leftAssignments : List Assignment := [
  .add 0 25040 25030,.add 1 25004 25030,.add 2 25004 25030,
  .add 3 25042 25030,.add 15 25010 25030,.add 16 25045 25030]

def rightAssignments : List Assignment := [
  .add 0 25041 25030,.add 1 25004 25030,.add 2 25004 25030,
  .add 3 25042 25030,.add 15 25011 25030,.add 16 25046 25030]

def returnAssignments : List Assignment := [
  .add 0 25000 25030,.add 1 25001 25030,.add 2 25002 25030,.add 3 25003 25030,
  .add 4 25004 25030,.add 5 25005 25030,.add 6 25006 25030,.add 7 25007 25030,
  .add 8 25031 25030,.add 15 25009 25030,.add 16 25045 25030,.add 17 25046 25030,
  .add 18 25012 25030,.add 19 25049 25030,.add 20 25014 25030]

def blockLengths : List ℕ := [
  (program rootAssignments).length,(program layoutAssignments).length,
  (program leftAssignments).length,NLAStridedRowCopyProgram.rowCopyProgram.length,
  (program rightAssignments).length,NLAStridedRowCopyProgram.rowCopyProgram.length,
  (program returnAssignments).length,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum

def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (program rootAssignments)
  | 1 => call 1 2 (program layoutAssignments)
  | 2 => call 2 3 (program leftAssignments)
  | 3 => call 3 4 NLAStridedRowCopyProgram.rowCopyProgram
  | 4 => call 4 5 (program rightAssignments)
  | 5 => call 5 6 NLAStridedRowCopyProgram.rowCopyProgram
  | 6 => call 6 7 (program returnAssignments)
  | _ => [.halt]

def repackProgram : Program := (List.range 8).flatMap block

theorem repackProgram_length : repackProgram.length=156 := by
  simp [repackProgram,List.range_succ,block,call,program_length,rootAssignments,layoutAssignments,
    leftAssignments,rightAssignments,returnAssignments,NLAStridedRowCopyProgram.rowCopyProgram_length]

end NLAFFTClientBatchedCoreLeafRepackProgram
