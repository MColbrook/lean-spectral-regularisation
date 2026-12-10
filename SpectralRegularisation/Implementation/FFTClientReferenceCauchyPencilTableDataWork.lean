module

/- Attributed higher-client port of ReferenceCauchyPencilTableDataWork; original guarded
source SHA256 6347b12eead8889a7be1351fe5a1006f20e30c9114e25ee55c7671ff6900c8a9. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTableCallsWork

@[expose] public section

/-! Static cache excludes changing row/column-derived entry offsets.
Every entry kernel recomputes its own derived offsets from the actual counters. -/
noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilTableData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAReferenceCauchyPencilLayout
open NLAFFTClientReferenceCauchyPencilTableProgram

structure Cached (n k lambda left right B : ℕ) (s : MachineState) : Prop where
  nArg : s.indices 43600=n
  kArg : s.indices 43601=k
  lambdaArg : s.indices 43604=lambda
  leftArg : s.indices 43605=left
  rightArg : s.indices 43606=right
  baseArg : s.indices 43607=B
  samplesArg : s.indices 43608=samples n
  gatherLeftArg : s.indices 43609=gatherLeft n k B
  gatherRightArg : s.indices 43610=gatherRight n k B
  scratchArg : s.indices 43611=scratch n k B
  squareArg : s.indices 43614=k*k
  p0Arg : s.indices 43617=p0Base n k B
  liveArg : s.indices 43619=evaluationBase n k B
  zero : s.indices 43630=0
  one : s.indices 43631=1
  two : s.indices 43632=2
  loopOne : s.indices 43800=1
  loopZero : s.indices 43801=0

def slots : List ℕ := [43600,43601,43604,43605,43606,43607,43608,43609,43610,43611,43614,43617,43619,43630,43631,43632,43800,43801]

theorem cached_transfer (n k lambda left right B : ℕ) (s t : MachineState)
    (h : Cached n k lambda left right B s)
    (hi : ∀ i,i∈slots → t.indices i=s.indices i) : Cached n k lambda left right B t := by
  constructor
  · exact (hi 43600 (by simp [slots])).trans h.nArg
  · exact (hi 43601 (by simp [slots])).trans h.kArg
  · exact (hi 43604 (by simp [slots])).trans h.lambdaArg
  · exact (hi 43605 (by simp [slots])).trans h.leftArg
  · exact (hi 43606 (by simp [slots])).trans h.rightArg
  · exact (hi 43607 (by simp [slots])).trans h.baseArg
  · exact (hi 43608 (by simp [slots])).trans h.samplesArg
  · exact (hi 43609 (by simp [slots])).trans h.gatherLeftArg
  · exact (hi 43610 (by simp [slots])).trans h.gatherRightArg
  · exact (hi 43611 (by simp [slots])).trans h.scratchArg
  · exact (hi 43614 (by simp [slots])).trans h.squareArg
  · exact (hi 43617 (by simp [slots])).trans h.p0Arg
  · exact (hi 43619 (by simp [slots])).trans h.liveArg
  · exact (hi 43630 (by simp [slots])).trans h.zero
  · exact (hi 43631 (by simp [slots])).trans h.one
  · exact (hi 43632 (by simp [slots])).trans h.two
  · exact (hi 43800 (by simp [slots])).trans h.loopOne
  · exact (hi 43801 (by simp [slots])).trans h.loopZero

theorem cached_after_settings (n k lambda left right B : ℕ) (s : MachineState)
    (h : Cached n k lambda left right B s) (assignments : List Assignment)
    (hOutside : ∀ a∈assignments,destination a∉slots) :
    Cached n k lambda left right B (run assignments s) := by
  apply cached_transfer n k lambda left right B s _ h
  intro i hi
  apply run_index_outside
  intro a ha heq
  apply hOutside a ha
  simpa only [←heq] using hi

theorem header_length : headerAssignments.length=25 := by rfl

theorem header_values (n k lambda left right B : ℕ) (s : MachineState)
    (hN : s.indices 43600=n) (hK : s.indices 43601=k)
    (hLambda : s.indices 43604=lambda) (hLeft : s.indices 43605=left)
    (hRight : s.indices 43606=right) (hB : s.indices 43607=B) :
    Cached n k lambda left right B (run headerAssignments s) := by
  constructor <;> simp [headerAssignments,NLAFFTClientReferenceCauchyPencilScalarEntry.setupAssignments,
    run,applyAssignment,destination,value,hN,hK,hLambda,hLeft,hRight,hB,
    samples,matrixGapEnd,p0Base,evaluationBase,gatherLeft,gatherRight,scratch,
    Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc]

theorem denominator_values (n k lambda left right B : ℕ) (s : MachineState)
    (h : Cached n k lambda left right B s) :
    NLAFFTClientScalarCauchyNumeratorSetup.Inputs n lambda lambda lambda (scratch n k B) (run denominatorAssignments s) := by
  constructor <;> simp [denominatorAssignments,run,applyAssignment,destination,value,h.nArg,h.lambdaArg,h.scratchArg,h.loopZero]

theorem copy_values (n k lambda left right B source : ℕ) (s : MachineState)
    (h : Cached n k lambda left right B s) (hSource : s.indices 42319=source) :
    let t:=run copyAssignments s
    t.indices 0=1 ∧ t.indices 1=samples n ∧ t.indices 2=samples n ∧ t.indices 3=samples n ∧
      t.indices 15=source ∧ t.indices 16=p0Base n k B := by
  simp [copyAssignments,run,applyAssignment,destination,value,h.samplesArg,h.p0Arg,h.loopZero,hSource]

theorem row_values (n k lambda left right B row : ℕ) (s : MachineState)
    (h : Cached n k lambda left right B s) (hRow : s.indices 43602=row) :
    (run rowAssignments s).indices 43602=row+1 ∧ (run rowAssignments s).indices 43603=0 := by
  simp [rowAssignments,run,applyAssignment,destination,value,h.loopOne,hRow]

theorem return_values (n k lambda left right B : ℕ) (s : MachineState)
    (h : Cached n k lambda left right B s) :
    let t:=run returnAssignments s
    t.indices 0=samples n ∧ t.indices 1=k ∧ t.indices 15=B ∧
      t.indices 16=evaluationBase n k B ∧ t.indices 18=s.indices 17 := by
  simp [returnAssignments,run,applyAssignment,destination,value,h.samplesArg,h.kArg,h.baseArg,h.liveArg,h.loopZero]

end NLAFFTClientReferenceCauchyPencilTableData
