module

public import SpectralRegularisation.Implementation.SourceRecoveryFactorCallWork
public import SpectralRegularisation.Implementation.SourceRecoveryCopyCallWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceSavedAdjointPaddingProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceRecoveryLayout NLASourceRecoveryProductCalls

def adjointArguments : List Assignment := [
  .add 0 8014 8010,.add 15 8019 8010,.add 16 9205 8010]
def negativeArguments : List Assignment := [
  .add 1500 8000 8010,.add 1501 8001 8010,.add 1502 8025 8010,.add 1503 9206 8010]
def zeroArguments : List Assignment := [.add 0 8014 8010,.add 16 9207 8010]
def stackArguments : List Assignment := [
  .add 7700 8001 8010,.add 7701 8000 8010,.add 7702 9206 8010,.add 7703 9207 8010,.add 7704 9208 8010]
def transposeArguments : List Assignment := [
  .add 1500 8027 8010,.add 1501 8000 8010,.add 1502 9208 8010,.add 1503 9209 8010]
def rightArguments : List Assignment := [
  .add 7700 8001 8010,.add 7701 8000 8010,.add 7702 9205 8010,.add 7703 9207 8010,.add 7704 9210 8010]

def paddingSources : List Program := [
  program adjointArguments,copyWordsProgram,
  program negativeArguments,NLARectangularConjugateTranspose.transposeProgram,
  program zeroArguments,NLAMemoryZero.zeroProgram,
  program stackArguments,NLASourceRowStackProgram.stackProgram,
  program transposeArguments,NLARectangularConjugateTranspose.transposeProgram,
  program rightArguments,NLASourceRowStackProgram.stackProgram]

def paddingClock (n w : ℕ) : ℕ :=
  (6*(2*w*n)+6)+80*(n+w+1)^2+(4*(2*w*n)+5)+(24*w*n+28)+
  80*(w+w+n+1)^2+(24*w*n+28)+35

theorem adjoint_low : LowArguments 8000 adjointArguments := by simp [LowArguments,adjointArguments,destination]
theorem negative_low : LowArguments 8000 negativeArguments := by simp [LowArguments,negativeArguments,destination]
theorem zero_low : LowArguments 8000 zeroArguments := by simp [LowArguments,zeroArguments,destination]
theorem stack_low : LowArguments 8000 stackArguments := by simp [LowArguments,stackArguments,destination]
theorem transpose_low : LowArguments 8000 transposeArguments := by simp [LowArguments,transposeArguments,destination]
theorem right_low : LowArguments 8000 rightArguments := by simp [LowArguments,rightArguments,destination]

theorem adjoint_inputs (n w y u v anchor : ℕ) (s : MachineState) (h : Caches n w y u v anchor s) :
    (run adjointArguments s).indices 0=2*w*n ∧
      (run adjointArguments s).indices 15=NLASourceGramLayout.adjointU n w y u v anchor ∧
      (run adjointArguments s).indices 16=savedAdjointU n w y u v anchor := by
  refine ⟨?_,?_,?_⟩
  · simp [adjointArguments,run,applyAssignment,value,destination,h.thin_words,h.zero]
    ring
  · simp [adjointArguments,run,applyAssignment,value,destination,h.adjoint_u,h.zero]
  · simp [adjointArguments,run,applyAssignment,value,destination,h.saved_adjoint_u,h.zero]

theorem negative_inputs (n w y u v anchor : ℕ) (s : MachineState) (h : Caches n w y u v anchor s) :
    NLARectangularConjugateTranspose.Inputs n w (NLASourceGramLayout.negativeAdjointV n w y u v anchor)
      (negativeV n w y u v anchor) (run negativeArguments s) := by
  constructor <;> simp [negativeArguments,run,applyAssignment,value,destination,
    h.order,h.width,h.negative_adjoint_v,h.negative_v_eq,h.zero]

theorem zero_inputs (n w y u v anchor : ℕ) (s : MachineState) (h : Caches n w y u v anchor s) :
    (run zeroArguments s).indices 0=2*w*n ∧ (run zeroArguments s).indices 16=zeroTable n w y u v anchor := by
  constructor
  · simp [zeroArguments,run,applyAssignment,value,destination,h.thin_words,h.zero]
    ring
  · simp [zeroArguments,run,applyAssignment,value,destination,h.zero_table,h.zero]

theorem stack_inputs (n w y u v anchor : ℕ) (s : MachineState) (h : Caches n w y u v anchor s) :
    NLASourceRowStackProgram.Inputs w n (negativeV n w y u v anchor) (zeroTable n w y u v anchor)
      (paddedStack n w y u v anchor) (run stackArguments s) := by
  constructor <;> simp [stackArguments,run,applyAssignment,value,destination,
    h.order,h.width,h.negative_v_eq,h.zero_table,h.padded_stack,h.zero]

theorem transpose_inputs (n w y u v anchor : ℕ) (s : MachineState) (h : Caches n w y u v anchor s) :
    NLARectangularConjugateTranspose.Inputs (w+w) n (paddedStack n w y u v anchor)
      (paddedLeft n w y u v anchor) (run transposeArguments s) := by
  constructor <;> simp [transposeArguments,run,applyAssignment,value,destination,
    h.order,h.doubled_width,h.padded_stack,h.padded_left,h.zero]

theorem right_inputs (n w y u v anchor : ℕ) (s : MachineState) (h : Caches n w y u v anchor s) :
    NLASourceRowStackProgram.Inputs w n (savedAdjointU n w y u v anchor) (zeroTable n w y u v anchor)
      (paddedRight n w y u v anchor) (run rightArguments s) := by
  constructor <;> simp [rightArguments,run,applyAssignment,value,destination,
    h.order,h.width,h.saved_adjoint_u,h.zero_table,h.padded_right,h.zero]

end NLASourceSavedAdjointPaddingProgram
