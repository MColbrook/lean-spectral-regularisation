module

public import SpectralRegularisation.Implementation.RootStoredRowDivisionExecutionWork
public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeExecutionWork

@[expose] public section

/-! Source-first internal scaled-cofactor caller. Two ordinary rectangular
transposes surround the actual stored-factor row divider; no square padding,
inverse/source oracle or input trace is used. The full adoption caller
produces the cofactor/factor arrays and their live spans. Nat125000..125199
is private; Nat123000..123199 is the reviewed borrowed row-divider bank. -/
noncomputable section
set_option autoImplicit false
namespace NLARootStoredColumnDivision
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

def cacheMap : List (ℕ×ℕ) :=
  [(125010,0),(125011,1),(125012,2),(125045,4500),(125031,31)]++
    (List.range 21).map (fun k=>(125115+k,15+k))

def initialAssignments : List Assignment :=
  [.literal 125090 0,.literal 125092 2]++
    cacheMap.map (fun x=>.add x.1 x.2 125090)++[
    .mul 125004 125000 125001,.mul 125005 125004 125092,
    .mul 125006 125001 125092,.mul 125007 125000 125092,
    .add 125020 125031 125006,.add 125021 125020 125005,
    .add 125022 125021 125007,.add 125023 125022 125005,
    .add 3200 125000 125090,.add 3201 125001 125090,
    .add 3202 125002 125090,.add 3203 125020 125090]

def rowAssignments : List Assignment := [
  .add 123000 125001 125090,.add 123001 125000 125090,
  .add 123002 125020 125090,.add 123003 125003 125090]

def transposeAssignments : List Assignment := [
  .add 3200 125001 125090,.add 3201 125000 125090,
  .add 3202 125020 125090,.add 3203 125022 125090]

def restoreAssignments : List Assignment := [
  .add 0 125010 125090,.add 1 125011 125090,.add 2 125012 125090,
  .add 4500 125045 125090]++
    ((List.range 21).filter (fun k=>decide (15+k≠31))).map
      (fun k=>.add (15+k) (125115+k) 125090)++[.add 31 125023 125090]

def sources : List Program := [NLANaturalIndexCode.program initialAssignments,
  NLAOrdinaryRectangularTransposeProgram.transposeProgram,
  NLANaturalIndexCode.program rowAssignments,NLARootStoredRowDivision.program,
  NLANaturalIndexCode.program transposeAssignments,
  NLAOrdinaryRectangularTransposeProgram.transposeProgram,
  NLANaturalIndexCode.program restoreAssignments]

def size : ℕ := (sources.map List.length).sum
def program : Program := chainCode sources 0 size++[.halt]
def outputBase (rows cols front : ℕ) : ℕ := front+2*cols+2*(rows*cols)+2*rows
def endBase (rows cols front : ℕ) : ℕ := outputBase rows cols front+2*(rows*cols)
def clock (rows cols : ℕ) : ℕ := 40*(rows*cols)+40*cols+21*rows+119

structure Inputs (rows cols source factors : ℕ) (s : MachineState) : Prop where
  rows_eq : s.indices 125000=rows
  cols_eq : s.indices 125001=cols
  source_eq : s.indices 125002=source
  factors_eq : s.indices 125003=factors

structure Result (rows cols source factors : ℕ) (initial final : MachineState) : Prop where
  output_pointer : final.indices 125022=outputBase rows cols (initial.indices 31)
  temporary_pointer : final.indices 125020=initial.indices 31+2*cols
  end_pointer : final.indices 125023=endBase rows cols (initial.indices 31)
  frontier : final.indices 31=endBase rows cols (initial.indices 31)
  words : ∀ i : Fin rows,∀ j : Fin cols,
    NLAPolynomialDegree.readComplex final.memory (final.indices 125022) (i.val*cols+j.val)=
      NLAPolynomialDegree.readComplex initial.memory source (i.val*cols+j.val)/
        ((initial.memory (factors+2*j.val):ℝ):ℂ)
  dimension : final.indices 0=initial.indices 0
  right_rank : final.indices 1=initial.indices 1
  left_rank : final.indices 2=initial.indices 2
  bits : final.indices 4500=initial.indices 4500
  metadata : ∀ i,15 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i
  indices : ∀ i,90000 ≤ i → (i < 123000 ∨ 123200 ≤ i) →
    (i < 125000 ∨ 125200 ≤ i) → final.indices i=initial.indices i
  reals : ∀ i,10 ≤ i → final.registers i=initial.registers i
  memory : ∀ a,a < initial.indices 31 ∨ final.indices 31 ≤ a → final.memory a=initial.memory a
  inputs : Inputs rows cols source factors final

def Protected (i : ℕ) : Prop := 125000 ≤ i ∧ i < 125200

def Outside (i : ℕ) : Prop := 90000 ≤ i ∧ (i < 123000 ∨ 123200 ≤ i) ∧
  (i < 125000 ∨ 125200 ≤ i)

structure Cache (rows cols source factors : ℕ) (original s : MachineState) : Prop where
  inputs : Inputs rows cols source factors s
  saved : ∀ d i,(d,i)∈cacheMap → s.indices d=original.indices i
  zero : s.indices 125090=0
  two : s.indices 125092=2
  product : s.indices 125004=rows*cols
  twice_product : s.indices 125005=2*(rows*cols)
  twice_cols : s.indices 125006=2*cols
  twice_rows : s.indices 125007=2*rows
  temporary : s.indices 125020=original.indices 31+2*cols
  temporary_end : s.indices 125021=original.indices 31+2*cols+2*(rows*cols)
  output : s.indices 125022=outputBase rows cols (original.indices 31)
  finish : s.indices 125023=endBase rows cols (original.indices 31)

structure Frame (rows cols : ℕ) (original s : MachineState) : Prop where
  memory : ∀ a,a < original.indices 31 ∨ endBase rows cols (original.indices 31) ≤ a →
    s.memory a=original.memory a
  indices : ∀ i,Outside i → s.indices i=original.indices i
  reals : ∀ i,10 ≤ i → s.registers i=original.registers i

theorem assignment_lengths : initialAssignments.length=40 ∧ rowAssignments.length=4 ∧
    transposeAssignments.length=4 ∧ restoreAssignments.length=25 := by decide

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted program s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,program,hp,size] using h

theorem clock_bound (rows cols : ℕ) : clock rows cols ≤ 400*(rows+1)*(cols+1) := by
  dsimp only [clock]
  nlinarith

end NLARootStoredColumnDivision
end
