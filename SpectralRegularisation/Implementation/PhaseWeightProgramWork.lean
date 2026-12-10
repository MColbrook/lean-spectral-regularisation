module

public import SpectralRegularisation.Implementation.ToomProductBackendWork
public import SpectralRegularisation.Implementation.PolynomialPadCopyWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def front : Program := [
  .indexLiteral 40003 0 1,.indexAdd 15 40002 40003 2,
  .copy 40 20 3,.copy 41 21 4,.halt]

def layoutAssignments (k : ℕ) : List Assignment := [
  .add 40004 17 40003,.add 40005 16 40003,
  .literal 40012 1,.literal 40013 2,.literal 40014 4,.literal 40015 (67*k),
  .add 40006 40000 40005,.sub 40007 40006 40012,
  .mul 40016 40005 40013,.mul 40017 40006 40013,.mul 40018 40006 40014,
  .mul 40019 40006 40015,.add 40008 40002 40016,.add 40009 40008 40017,
  .add 40010 40009 40017,.add 40011 40010 40018,.add 40020 40011 40019,
  .add 0 40006 40003,.add 1 40000 40003,.add 16 40001 40003,.add 17 40008 40003]

def taylorPadAssignments : List Assignment := [
  .add 0 40006 40003,.add 1 40005 40003,.add 16 40002 40003,.add 17 40009 40003]

def productAssignments : List Assignment := [
  .add 0 40006 40003,.add 15 40008 40003,.add 16 40009 40003,
  .add 17 40010 40003,.add 18 40011 40003]

def returnAssignments : List Assignment := [
  .add 0 40007 40003,.add 15 40010 40003,.add 17 40020 40003,.add 19 40004 40003]

def blockLengths (k : ℕ) : List ℕ :=
  [5,45,22,41,5,41,6,(NLAToomRootProgram.rootProgram k).length,5]

def address (k b : ℕ) : ℕ := ((blockLengths k).take b).sum

def call (k b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address k b) (.copy 0 0 (address k next)))

def block (k b : ℕ) : Program := match b with
  | 0 => call k 0 1 front
  | 1 => call k 1 2 NLADyadicWeightBudget.weightPreprocessProgram
  | 2 => call k 2 3 (program (layoutAssignments k))
  | 3 => call k 3 4 NLAPolynomialPadCopy.padCopyProgram
  | 4 => call k 4 5 (program taylorPadAssignments)
  | 5 => call k 5 6 NLAPolynomialPadCopy.padCopyProgram
  | 6 => call k 6 7 (program productAssignments)
  | 7 => call k 7 8 (NLAToomRootProgram.rootProgram k)
  | 8 => (program returnAssignments).map (relocateInstruction (address k 8) .halt)
  | _ => []

def weightProgram (k : ℕ) : Program := (List.range 9).flatMap (block k)

theorem front_length : front.length=5 := by decide
theorem layoutAssignments_length (k : ℕ) : (layoutAssignments k).length=21 := by rfl
theorem taylorPadAssignments_length : taylorPadAssignments.length=4 := by decide
theorem productAssignments_length : productAssignments.length=5 := by decide
theorem returnAssignments_length : returnAssignments.length=4 := by decide

theorem weightProgram_length (k : ℕ) :
    (weightProgram k).length=(NLAToomRootProgram.rootProgram k).length+170 := by
  simp [weightProgram,List.range_succ,block,call,program_length,front_length,
    NLADyadicWeightBudget.weightPreprocessProgram_length,layoutAssignments_length,
    NLAPolynomialPadCopy.padCopyProgram_length,taylorPadAssignments_length,
    productAssignments_length,returnAssignments_length]
  omega

end NLAPhaseWeightProgram
