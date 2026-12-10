module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentProgramWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentRawMeaningWork

@[expose] public section

/-! Raw two-table execution invariant. The scalar values are exact real
parts, so neither Hermitian structure nor positivity is a premise. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentExecutionData
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationMixedMomentContraction
open scoped BigOperators

def conjugateBase (n B : ℕ) : ℕ := B+2*n
def productBase (n m B : ℕ) : ℕ := conjugateBase n B+2*m
def pairingBase (n m B : ℕ) : ℕ := productBase n m B+2*m
def finalEnd (n m B : ℕ) : ℕ := pairingBase n m B+2

def Protected (i : ℕ) : Prop :=
  (116000 ≤ i ∧ i ≤ 116048) ∨ (116090 ≤ i ∧ i ≤ 116095)

def rowForm (m C G t : ℕ) (memory : ℕ → ℝ) : ℂ :=
  ∑ j : Fin m,∑ l : Fin m,
    star (readComplex memory C (m*t+j.val))*
      readComplex memory G ((m*m)*t+m*j.val+l.val)*readComplex memory C (m*t+l.val)

structure Cache (initial : MachineState) (t : ℕ) (s : MachineState) : Prop where
  targets : s.indices 116000=initial.indices 0
  features : s.indices 116001=initial.indices 1
  coefficients : s.indices 116010=initial.indices 15
  moments : s.indices 116011=initial.indices 16
  old_frontier : s.indices 116004=initial.indices 31
  conjugate : s.indices 116012=conjugateBase (initial.indices 0) (initial.indices 31)
  product : s.indices 116013=productBase (initial.indices 0) (initial.indices 1) (initial.indices 31)
  pairing : s.indices 116014=pairingBase (initial.indices 0) (initial.indices 1) (initial.indices 31)
  frontier : s.indices 116015=finalEnd (initial.indices 0) (initial.indices 1) (initial.indices 31)
  counter : s.indices 116016=t
  square : s.indices 116093=initial.indices 1*initial.indices 1
  zero : s.indices 116090=0
  one : s.indices 116091=1
  two : s.indices 116092=2
  bits : s.indices 116048=initial.indices 4500
  metadata : ∀ i,18 ≤ i → i ≤ 35 → s.indices (116030+(i-18))=initial.indices i

structure RowInputs (n m C G B t : ℕ) (s : MachineState) : Prop where
  targets : s.indices 116000=n
  features : s.indices 116001=m
  coefficients : s.indices 116010=C
  moments : s.indices 116011=G
  frontier : s.indices 116004=B
  conjugate : s.indices 116012=conjugateBase n B
  product : s.indices 116013=productBase n m B
  pairing : s.indices 116014=pairingBase n m B
  counter : s.indices 116016=t
  square : s.indices 116093=m*m
  zero : s.indices 116090=0
  one : s.indices 116091=1
  two : s.indices 116092=2

structure RowResult (n m C G B t : ℕ) (before after : MachineState) : Prop where
  word : readComplex after.memory B t=((rowForm m C G t before.memory).re:ℂ)
  memory : ∀ a : ℕ,(a < B+2*t ∨ B+2*t+2 ≤ a) →
    (a < conjugateBase n B ∨ finalEnd n m B ≤ a) → after.memory a=before.memory a
  protected_indices : ∀ i,Protected i → after.indices i=before.indices i
  indices : ∀ i,47200 ≤ i → (i<116000 ∨ 116200 ≤ i) → after.indices i=before.indices i
  registers : ∀ i,83 ≤ i → after.registers i=before.registers i

structure Prefix (initial : MachineState) (e : ℕ) (s : MachineState) : Prop where
  values : ∀ t : Fin (initial.indices 0),t.val<e →
    readComplex s.memory (initial.indices 31) t.val=((rawForm initial t).re:ℂ)
  memory : ∀ a : ℕ,a < initial.indices 31 ∨
    finalEnd (initial.indices 0) (initial.indices 1) (initial.indices 31) ≤ a → s.memory a=initial.memory a
  indices : ∀ i,47200 ≤ i → (i<116000 ∨ 116200 ≤ i) → s.indices i=initial.indices i
  registers : ∀ i,83 ≤ i → s.registers i=initial.registers i

structure Result (initial final : MachineState) : Prop where
  targets : final.indices 0=initial.indices 0
  features : final.indices 1=initial.indices 1
  bits : final.indices 4500=initial.indices 4500
  output : final.indices 15=initial.indices 31
  coefficients : final.indices 116010=initial.indices 15
  moments : final.indices 116011=initial.indices 16
  frontier : final.indices 31=finalEnd (initial.indices 0) (initial.indices 1) (initial.indices 31)
  values : ∀ t : Fin (initial.indices 0),readComplex final.memory (final.indices 15) t.val=((rawForm initial t).re:ℂ)
  metadata : ∀ i,18 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i
  indices : ∀ i,47200 ≤ i → (i<116000 ∨ 116200 ≤ i) → final.indices i=initial.indices i
  registers : ∀ i,83 ≤ i → final.registers i=initial.registers i
  memory : ∀ a : ℕ,a < initial.indices 31 ∨ final.indices 31 ≤ a → final.memory a=initial.memory a

end NLALocalIterationMixedMomentExecutionData
end
