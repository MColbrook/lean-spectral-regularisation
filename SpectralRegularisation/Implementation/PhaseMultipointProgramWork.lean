module

public import SpectralRegularisation.Implementation.PolynomialMultipointRuntimeWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseMultipointProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def mesh (N : ℕ) : ℕ := 100*N
def sampleCount (N : ℕ) : ℕ := 4*(mesh N+1)
def evaluationArena (N B : ℕ) : ℕ := B+2*sampleCount N

def setupAssignments : List Assignment := [
  .literal 38010 0,.literal 38011 1,.literal 38012 2,.literal 38013 4,.literal 38014 100,
  .add 38000 0 38010,.add 38001 15 38010,.add 38002 17 38010,
  .mul 38004 38014 38000,.add 38008 38004 38011,.mul 38005 38013 38008,
  .mul 38009 38012 38005,.add 38003 38002 38009]
def gridAssignments : List Assignment := [.add 0 38004 38010,.add 5 38002 38010]
def multipointAssignments : List Assignment := [
  .add 0 38000 38010,.add 1 38005 38010,.add 15 38001 38010,
  .add 16 38002 38010,.add 17 38003 38010]
def argmaxAssignments : List Assignment := [
  .add 38006 2636 38010,.add 0 38005 38010,.add 5 38006 38010]

def blockLengths (k : ℕ) : List ℕ := [
  (program setupAssignments).length,1,(program gridAssignments).length,
  NLACayleyGridMachine.gridProgram.length,(program multipointAssignments).length,
  (NLAPolynomialMultipointProgram.rootProgram k).length,(program argmaxAssignments).length,
  NLAComplexArgmax.argmaxProgram.length,7]
def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum
def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))
def selectionCode (k : ℕ) : Program := [
  .indexMul 38007 4 38012 (address k 8+1),
  .indexAdd 38007 38002 38007 (address k 8+2),
  .read 4 38007 (address k 8+3),
  .indexAdd 38007 38007 38011 (address k 8+4),
  .read 5 38007 (address k 8+5),
  .indexAdd 1 4 38010 (address k 8+6),.halt]
def block (k : ℕ) : ℕ → Program
  | 0 => call k 0 1 (program setupAssignments)
  | 1 => [.copy 10 40 (address k 2)]
  | 2 => call k 2 3 (program gridAssignments)
  | 3 => call k 3 4 NLACayleyGridMachine.gridProgram
  | 4 => call k 4 5 (program multipointAssignments)
  | 5 => call k 5 6 (NLAPolynomialMultipointProgram.rootProgram k)
  | 6 => call k 6 7 (program argmaxAssignments)
  | 7 => call k 7 8 NLAComplexArgmax.argmaxProgram
  | _ => selectionCode k
def phaseProgram (k : ℕ) : Program := (List.range 9).flatMap (block k)

theorem setupAssignments_length : setupAssignments.length=13 := by decide
theorem gridAssignments_length : gridAssignments.length=2 := by decide
theorem multipointAssignments_length : multipointAssignments.length=5 := by decide
theorem argmaxAssignments_length : argmaxAssignments.length=3 := by decide
theorem selectionCode_length (k : ℕ) : (selectionCode k).length=7 := by rfl
theorem phaseProgram_length (k : ℕ) :
    (phaseProgram k).length=(NLAPolynomialMultipointProgram.rootProgram k).length+93 := by
  simp [phaseProgram,List.range_succ,block,call,selectionCode,program_length,
    setupAssignments_length,gridAssignments_length,multipointAssignments_length,argmaxAssignments_length,
    NLACayleyGridMachine.gridProgram_length,NLAComplexArgmax.argmaxProgram_length]
  omega

end NLAPhaseMultipointProgram
