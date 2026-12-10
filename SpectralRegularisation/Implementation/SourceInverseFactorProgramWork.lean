module

public import SpectralRegularisation.Implementation.SourceRecoveryArrayCallsWork
public import SpectralRegularisation.Implementation.SourceInverseRecoveryAlgebraWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceInverseFactorProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceRecoveryProductCalls

structure Inputs (n w k u v left right negative : ℕ) (s : MachineState) : Prop where
  order : s.indices 9000=n
  width : s.indices 9001=w
  k_eq : s.indices 9002=k
  u_eq : s.indices 9003=u
  v_eq : s.indices 9004=v
  left_eq : s.indices 9005=left
  right_eq : s.indices 9006=right
  negative_eq : s.indices 9007=negative

structure Caches (n w k u v left right negative : ℕ) (s : MachineState) : Prop extends Inputs n w k u v left right negative s where
  zero : s.indices 9010=0
  count : s.indices 9013=2*n*w

def allocationArguments : List Assignment := [
  .literal 9010 0,.literal 9011 2,.mul 9012 9000 9001,.mul 9013 9012 9011]
def denseArguments : List Assignment := [
  .add 1600 9000 9010,.add 1601 9001 9010,.add 1602 9002 9010,
  .add 1603 9003 9010,.add 1604 9005 9010]
def skinnyArguments : List Assignment := [
  .add 1700 9000 9010,.add 1701 9001 9010,.add 1702 9002 9010,
  .add 1703 9004 9010,.add 1704 9006 9010]
def negativeArguments : List Assignment := [
  .add 0 9013 9010,.add 15 9005 9010,.add 17 9007 9010]

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program allocationArguments,
  program denseArguments,NLADenseSkinnyProgram.denseSkinnyProgram scheme,
  program skinnyArguments,NLASkinnyDenseProgram.skinnyDenseProgram scheme,
  program negativeArguments,NLASourceWordNegation.negateProgram]

def factorProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (programSize (sources scheme))++[.halt]

def clock (q R n w : ℕ) : ℕ :=
  NLADenseSkinnyRoot.rootClock q R n w+NLASkinnyDenseProgram.rootClock q R n w+7*(2*n*w)+31

theorem cache_transfer (n w k u v left right negative : ℕ) {s t : MachineState}
    (h : Caches n w k u v left right negative s)
    (hi : ∀ i, 8000 ≤ i → t.indices i=s.indices i) : Caches n w k u v left right negative t := by
  exact ⟨⟨(hi 9000 (by decide)).trans h.order,(hi 9001 (by decide)).trans h.width,
    (hi 9002 (by decide)).trans h.k_eq,(hi 9003 (by decide)).trans h.u_eq,
    (hi 9004 (by decide)).trans h.v_eq,(hi 9005 (by decide)).trans h.left_eq,
    (hi 9006 (by decide)).trans h.right_eq,(hi 9007 (by decide)).trans h.negative_eq⟩,
    (hi 9010 (by decide)).trans h.zero,(hi 9013 (by decide)).trans h.count⟩

theorem reset_cache (n w k u v left right negative : ℕ) (s : MachineState)
    (h : Caches n w k u v left right negative s) : Caches n w k u v left right negative {s with pc:=0} :=
  cache_transfer _ _ _ _ _ _ _ _ h (by intro i hi;rfl)

theorem allocation_values (n w k u v left right negative : ℕ) (s : MachineState)
    (h : Inputs n w k u v left right negative s) :
    Caches n w k u v left right negative (run allocationArguments s) := by
  constructor
  · constructor <;> simp [allocationArguments,run,applyAssignment,value,destination,
      h.order,h.width,h.k_eq,h.u_eq,h.v_eq,h.left_eq,h.right_eq,h.negative_eq]
  · simp [allocationArguments,run,applyAssignment,value,destination]
  · simp [allocationArguments,run,applyAssignment,value,destination,h.order,h.width]
    ring

theorem allocation_frame (s : MachineState) (i : ℕ) (hi : 8000 ≤ i)
    (hOutside : i<9010 ∨ 9014 ≤ i) : (run allocationArguments s).indices i=s.indices i := by
  apply run_index_outside
  simp [allocationArguments,destination]
  omega

theorem dense_low : LowArguments 8000 denseArguments := by simp [LowArguments,denseArguments,destination]
theorem skinny_low : LowArguments 8000 skinnyArguments := by simp [LowArguments,skinnyArguments,destination]
theorem negative_low : LowArguments 8000 negativeArguments := by simp [LowArguments,negativeArguments,destination]

theorem dense_inputs (n w k u v left right negative : ℕ) (s : MachineState)
    (h : Caches n w k u v left right negative s) :
    NLADenseSkinnySetup.RawInputs n w k u left (run denseArguments s) := by
  constructor <;> simp [denseArguments,run,applyAssignment,value,destination,
    h.order,h.width,h.k_eq,h.u_eq,h.left_eq,h.zero]

theorem skinny_inputs (n w k u v left right negative : ℕ) (s : MachineState)
    (h : Caches n w k u v left right negative s) :
    NLASkinnyDenseProgram.Inputs n w k v right (run skinnyArguments s) := by
  constructor <;> simp [skinnyArguments,run,applyAssignment,value,destination,
    h.order,h.width,h.k_eq,h.v_eq,h.right_eq,h.zero]

theorem negative_inputs (n w k u v left right negative : ℕ) (s : MachineState)
    (h : Caches n w k u v left right negative s) :
    (run negativeArguments s).indices 0=2*n*w ∧
      (run negativeArguments s).indices 15=left ∧ (run negativeArguments s).indices 17=negative := by
  constructor
  · simp [negativeArguments,run,applyAssignment,value,destination,h.zero,h.count]
  constructor <;> simp [negativeArguments,run,applyAssignment,value,destination,h.zero,h.left_eq,h.negative_eq]

end NLASourceInverseFactorProgram
