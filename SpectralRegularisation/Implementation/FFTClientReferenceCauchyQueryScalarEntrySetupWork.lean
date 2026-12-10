module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryScalarEntrySetupWork; original source SHA256
a59697e97ed347a16b01628b809570ef21d2fc4c41e917405196667a6c3e0d25. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryScalarEntryProgramWork

@[expose] public section

/-! Ordinary setup and cached geometry for the pending complete one-entry
Cauchy call. All addresses are calculated by the actual assignment prefix. -/
noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryScalarEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientReferenceCauchyQueryLayout

structure Geometry (n k r row column lambda left right B : ℕ) (s : MachineState) : Prop where
  nArg : s.indices 43600=n
  kArg : s.indices 43601=k
  rowArg : s.indices 43602=row
  columnArg : s.indices 43603=column
  lambdaArg : s.indices 43604=lambda
  leftArg : s.indices 43605=left
  rightArg : s.indices 43606=right
  baseArg : s.indices 43607=B
  samplesArg : s.indices 43608=samples r
  gatherLeftArg : s.indices 43609=gatherLeft n k r B
  gatherRightArg : s.indices 43610=gatherRight n k r B
  scratchArg : s.indices 43611=scratch n k r B
  entryArg : s.indices 43612=row*k+column
  targetArg : s.indices 43613=B+2*(row*k+column)
  squareArg : s.indices 43614=k*k
  p0Arg : s.indices 43617=p0Base n k r B
  evaluationArg : s.indices 43619=evaluationBase n k r B
  zero : s.indices 43630=0
  one : s.indices 43631=1
  two : s.indices 43632=2

def geometryAddresses : List ℕ := [43600,43601,43602,43603,43604,43605,43606,43607,
  43608,43609,43610,43611,43612,43613,43614,43617,43619,43630,43631,43632]

theorem geometry_transfer (n k r row column lambda left right B : ℕ) (s t : MachineState)
    (h : Geometry n k r row column lambda left right B s)
    (hi : ∀ i,i∈geometryAddresses → t.indices i=s.indices i) : Geometry n k r row column lambda left right B t := by
  constructor
  · exact (hi _ (by simp [geometryAddresses])).trans h.nArg
  · exact (hi _ (by simp [geometryAddresses])).trans h.kArg
  · exact (hi _ (by simp [geometryAddresses])).trans h.rowArg
  · exact (hi _ (by simp [geometryAddresses])).trans h.columnArg
  · exact (hi _ (by simp [geometryAddresses])).trans h.lambdaArg
  · exact (hi _ (by simp [geometryAddresses])).trans h.leftArg
  · exact (hi _ (by simp [geometryAddresses])).trans h.rightArg
  · exact (hi _ (by simp [geometryAddresses])).trans h.baseArg
  · exact (hi _ (by simp [geometryAddresses])).trans h.samplesArg
  · exact (hi _ (by simp [geometryAddresses])).trans h.gatherLeftArg
  · exact (hi _ (by simp [geometryAddresses])).trans h.gatherRightArg
  · exact (hi _ (by simp [geometryAddresses])).trans h.scratchArg
  · exact (hi _ (by simp [geometryAddresses])).trans h.entryArg
  · exact (hi _ (by simp [geometryAddresses])).trans h.targetArg
  · exact (hi _ (by simp [geometryAddresses])).trans h.squareArg
  · exact (hi _ (by simp [geometryAddresses])).trans h.p0Arg
  · exact (hi _ (by simp [geometryAddresses])).trans h.evaluationArg
  · exact (hi _ (by simp [geometryAddresses])).trans h.zero
  · exact (hi _ (by simp [geometryAddresses])).trans h.one
  · exact (hi _ (by simp [geometryAddresses])).trans h.two

theorem setup_values (n k r row column lambda left right B : ℕ) (s : MachineState)
    (hN : s.indices 43600=n) (hK : s.indices 43601=k)
    (hRow : s.indices 43602=row) (hColumn : s.indices 43603=column)
    (hLambda : s.indices 43604=lambda) (hLeft : s.indices 43605=left)
    (hRight : s.indices 43606=right) (hB : s.indices 43607=B) (hR : s.indices 44000=r) :
    Geometry n k r row column lambda left right B (run setupAssignments s) := by
  constructor <;> simp [setupAssignments,run,applyAssignment,destination,value,
    hN,hK,hRow,hColumn,hLambda,hLeft,hRight,hB,hR,samples,matrixGapEnd,p0Base,
    evaluationBase,gatherLeft,gatherRight,scratch,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc]

theorem setting_keeps_geometry (assignments : List Assignment)
    (hAssignments : assignments=leftAssignments ∨ assignments=rightAssignments ∨
      assignments=scalarAssignments ∨ assignments=firstScatterAssignments ∨
      assignments=gatherAssignments ∨ assignments=secondScatterAssignments)
    (s : MachineState) (i : ℕ) (hi : i∈geometryAddresses) : (run assignments s).indices i=s.indices i := by
  apply run_index_outside
  rcases hAssignments with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [geometryAddresses] at hi <;>
    simp [leftAssignments,rightAssignments,scalarAssignments,firstScatterAssignments,
      gatherAssignments,secondScatterAssignments,destination] <;> omega

theorem left_values (n k r row column lambda left right B : ℕ) (s : MachineState)
    (h : Geometry n k r row column lambda left right B s) :
    let t:=run leftAssignments s
    t.indices 0=1 ∧ t.indices 1=n ∧ t.indices 2=n ∧ t.indices 3=n ∧
      t.indices 15=left+2*(row*n) ∧ t.indices 16=gatherLeft n k r B := by
  simp [leftAssignments,run,applyAssignment,destination,value,h.nArg,h.rowArg,h.leftArg,
    h.gatherLeftArg,h.zero,h.two,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem right_values (n k r row column lambda left right B : ℕ) (s : MachineState)
    (h : Geometry n k r row column lambda left right B s) :
    let t:=run rightAssignments s
    t.indices 0=n ∧ t.indices 1=1 ∧ t.indices 2=k ∧ t.indices 3=1 ∧
      t.indices 15=right+2*column ∧ t.indices 16=gatherRight n k r B := by
  simp [rightAssignments,run,applyAssignment,destination,value,h.nArg,h.kArg,h.columnArg,
    h.rightArg,h.gatherRightArg,h.zero,h.two,Nat.mul_comm]

theorem scalar_values (n k r row column lambda left right B : ℕ) (s : MachineState)
    (h : Geometry n k r row column lambda left right B s) :
    NLAFFTClientScalarCauchyNumeratorSetup.Inputs n lambda (gatherLeft n k r B) (gatherRight n k r B) (scratch n k r B)
      (run scalarAssignments s) := by
  constructor <;> simp [scalarAssignments,run,applyAssignment,destination,value,
    h.nArg,h.lambdaArg,h.gatherLeftArg,h.gatherRightArg,h.scratchArg,h.zero]

end NLAFFTClientReferenceCauchyQueryScalarEntry
