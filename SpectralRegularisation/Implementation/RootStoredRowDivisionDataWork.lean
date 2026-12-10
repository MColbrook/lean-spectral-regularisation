module

public import SpectralRegularisation.Implementation.VectorRawScaleWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentLoopCodeWork

@[expose] public section

/-! Attributed actual raw-scaler wrapper: divide each row of an actual rectangular
complex table by its own stored positive real factor. This is an internal
adoption helper. Prebody boundary approved by the independent H AI review. The full literal caller produces the positive factor table
and the array separation; neither is a new assumption of Theorem1.1. -/
noncomputable section
set_option autoImplicit false
namespace NLARootStoredRowDivision
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def initialAssignments : List Assignment := [
  .literal 123090 0,.literal 123091 1,.literal 123092 2,.literal 123010 0]

def setupProgram : Program := [
  .indexMul 123011 123010 123001 1,
  .indexMul 123012 123011 123092 2,
  .indexAdd 15 123002 123012 3,
  .indexAdd 16 123001 123090 4,
  .indexMul 123013 123010 123092 5,
  .indexAdd 123014 123003 123013 6,
  .read 8 123014 7,.literal 9 0 8,.halt]

def rowSources : List Program := [setupProgram,NLAComplexPolynomialScale.scaleProgram]
def rowSize : ℕ := (rowSources.map List.length).sum
def rowProgram : Program := chainCode rowSources 0 rowSize++[.halt]
def loopProgram : Program :=
  NLALocalIterationMixedMomentLoopCode.code 123010 123000 123091 rowProgram

def sources : List Program := [NLANaturalIndexCode.program initialAssignments,loopProgram]
def size : ℕ := (sources.map List.length).sum
def program : Program := chainCode sources 0 size++[.halt]
def clock (rows cols : ℕ) : ℕ := rows*(18*cols+19)+7

structure Inputs (rows cols source factors : ℕ) (s : MachineState) : Prop where
  rows_eq : s.indices 123000=rows
  cols_eq : s.indices 123001=cols
  source_eq : s.indices 123002=source
  factors_eq : s.indices 123003=factors

structure Result (rows cols source factors : ℕ) (initial final : MachineState) : Prop where
  words : ∀ i : Fin rows,∀ j : Fin cols,
    NLAPolynomialDegree.readComplex final.memory source (i.val*cols+j.val)=
      NLAPolynomialDegree.readComplex initial.memory source (i.val*cols+j.val)/
        ((initial.memory (factors+2*i.val):ℝ):ℂ)
  memory : ∀ a,a < source ∨ source+2*(rows*cols) ≤ a → final.memory a=initial.memory a
  indices : ∀ i,59700 ≤ i → (i < 123000 ∨ 123200 ≤ i) → final.indices i=initial.indices i
  reals : ∀ i,10 ≤ i → final.registers i=initial.registers i
  inputs : Inputs rows cols source factors final

def Outside (i : ℕ) : Prop := 59700 ≤ i ∧ (i < 123000 ∨ 123200 ≤ i)
def Protected (i : ℕ) : Prop :=
  (123000 ≤ i ∧ i ≤ 123003) ∨ i=123010 ∨ (123090 ≤ i ∧ i ≤ 123092)

structure Cache (rows cols source factors row : ℕ) (s : MachineState) : Prop
    extends Inputs rows cols source factors s where
  counter : s.indices 123010=row
  zero : s.indices 123090=0
  one : s.indices 123091=1
  two : s.indices 123092=2

structure RowResult (cols source factors row : ℕ) (before after : MachineState) : Prop where
  words : ∀ j : Fin cols,
    NLAPolynomialDegree.readComplex after.memory source (row*cols+j.val)=
      NLAPolynomialDegree.readComplex before.memory source (row*cols+j.val)/
        ((before.memory (factors+2*row):ℝ):ℂ)
  memory : ∀ a,a < source+2*(row*cols) ∨ source+2*(row*cols)+2*cols ≤ a →
    after.memory a=before.memory a
  protected_indices : ∀ i,Protected i → after.indices i=before.indices i
  indices : ∀ i,Outside i → after.indices i=before.indices i
  reals : ∀ i,10 ≤ i → after.registers i=before.registers i

structure Prefix (rows cols source factors e : ℕ) (initial s : MachineState) : Prop where
  words : ∀ i : Fin rows,i.val < e → ∀ j : Fin cols,
    NLAPolynomialDegree.readComplex s.memory source (i.val*cols+j.val)=
      NLAPolynomialDegree.readComplex initial.memory source (i.val*cols+j.val)/
        ((initial.memory (factors+2*i.val):ℝ):ℂ)
  memory : ∀ a,a < source ∨ source+2*(e*cols) ≤ a → s.memory a=initial.memory a
  indices : ∀ i,Outside i → s.indices i=initial.indices i
  reals : ∀ i,10 ≤ i → s.registers i=initial.registers i

theorem assignment_lengths : initialAssignments.length=4 ∧ setupProgram.length=9 := by decide

theorem row_halted (s : MachineState) (hp : s.pc=rowSize) : Halted rowProgram s := by
  have h:=instruction_at_prefix (chainCode rowSources 0 rowSize) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,rowProgram,hp,rowSize] using h

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted program s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,program,hp,size] using h

theorem clock_bound (rows cols : ℕ) : clock rows cols ≤ 100*(rows+1)*(cols+1) := by
  dsimp only [clock]
  nlinarith

end NLARootStoredRowDivision
end
