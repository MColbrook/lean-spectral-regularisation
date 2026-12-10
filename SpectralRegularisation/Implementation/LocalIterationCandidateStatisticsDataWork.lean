module

public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsProgramWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsMeaningDataWork

@[expose] public section

/-! Raw word meanings and finite loop state for exact candidate statistics.
The paired norm tables and ordinary bilinear pairing remain unnormalized.
No positivity, inverse, selected vector, accuracy or history is assumed. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatisticsData
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationCandidateStatistics
open scoped BigOperators

def transposeBase (n B : ℕ) : ℕ := B+2*n
def alphaBase (n B : ℕ) : ℕ := transposeBase n B+2*(n*n)
def betaBase (n B : ℕ) : ℕ := alphaBase n B+2*n
def pairingBase (n B : ℕ) : ℕ := betaBase n B+2*n
def finalEnd (n B : ℕ) : ℕ := pairingBase n B+2*n

def Protected (i : ℕ) : Prop :=
  (113600 ≤ i ∧ i ≤ 113648) ∨ (113690 ≤ i ∧ i ≤ 113692)

structure Cache (initial : MachineState) (j : ℕ) (t : MachineState) : Prop where
  n : t.indices 113600=initial.indices 0
  old_width : t.indices 113601=initial.indices 1
  old_frontier : t.indices 113604=initial.indices 31
  X : t.indices 113610=initial.indices 15
  Y : t.indices 113611=initial.indices 16
  transpose : t.indices 113612=transposeBase (initial.indices 0) (initial.indices 31)
  alpha : t.indices 113613=alphaBase (initial.indices 0) (initial.indices 31)
  beta : t.indices 113614=betaBase (initial.indices 0) (initial.indices 31)
  pairing : t.indices 113615=pairingBase (initial.indices 0) (initial.indices 31)
  counter : t.indices 113616=j
  frontier : t.indices 113617=finalEnd (initial.indices 0) (initial.indices 31)
  zero : t.indices 113690=0
  one : t.indices 113691=1
  two : t.indices 113692=2
  bits : t.indices 113648=initial.indices 4500
  metadata : ∀ i,18 ≤ i → i ≤ 35 → t.indices (113630+(i-18))=initial.indices i

structure RowInputs (n Xt Y alpha beta pair j : ℕ) (t : MachineState) : Prop where
  n : t.indices 113600=n
  Y : t.indices 113611=Y
  transpose : t.indices 113612=Xt
  alpha : t.indices 113613=alpha
  beta : t.indices 113614=beta
  pairing : t.indices 113615=pair
  counter : t.indices 113616=j
  zero : t.indices 113690=0
  one : t.indices 113691=1
  two : t.indices 113692=2

structure RowResult (n Xt Y alphaPtr betaPtr pairPtr j : ℕ) (before after : MachineState) : Prop where
  alpha : readComplex after.memory alphaPtr j=(NLAVectorSquaredSumProgram.value n 1 (Xt+2*n*j) before.memory:ℂ)
  beta : readComplex after.memory betaPtr j=(NLAVectorSquaredSumProgram.value n 1 (Y+2*n*j) before.memory:ℂ)
  pairing : readComplex after.memory pairPtr j=
    ∑ k∈Finset.range n,readComplex before.memory Y (n*j+k)*readComplex before.memory Xt (n*j+k)
  memory : ∀ a : ℕ,(a < alphaPtr+2*j ∨ alphaPtr+2*j+2 ≤ a) →
    (a < betaPtr+2*j ∨ betaPtr+2*j+2 ≤ a) → (a < pairPtr+2*j ∨ pairPtr+2*j+2 ≤ a) →
    after.memory a=before.memory a
  protected_indices : ∀ i,Protected i → after.indices i=before.indices i
  indices : ∀ i,47200 ≤ i → (i<59000 ∨ 59106 ≤ i) → (i<113600 ∨ 113700 ≤ i) →
    after.indices i=before.indices i
  registers : ∀ i,67 ≤ i → after.registers i=before.registers i

structure Prefix (initial : MachineState) (e : ℕ) (t : MachineState) : Prop where
  alpha : ∀ j : Fin (initial.indices 0),j.val<e →
    readComplex t.memory (alphaBase (initial.indices 0) (initial.indices 31)) j.val=(columnSquare initial j:ℂ)
  beta : ∀ j : Fin (initial.indices 0),j.val<e →
    readComplex t.memory (betaBase (initial.indices 0) (initial.indices 31)) j.val=(rowSquare initial j:ℂ)
  pairing : ∀ j : Fin (initial.indices 0),j.val<e →
    readComplex t.memory (pairingBase (initial.indices 0) (initial.indices 31)) j.val=pairing initial j
  transpose : ∀ i j : Fin (initial.indices 0),
    readComplex t.memory (transposeBase (initial.indices 0) (initial.indices 31)) (initial.indices 0*i.val+j.val)=
      readComplex initial.memory (initial.indices 15) (initial.indices 0*j.val+i.val)
  memory : ∀ a : ℕ,a < initial.indices 31 ∨ finalEnd (initial.indices 0) (initial.indices 31) ≤ a →
    t.memory a=initial.memory a
  indices : ∀ i,47200 ≤ i → (i<59000 ∨ 59106 ≤ i) → (i<113600 ∨ 113700 ≤ i) →
    t.indices i=initial.indices i
  registers : ∀ i,67 ≤ i → t.registers i=initial.registers i

structure Result (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  width : final.indices 1=initial.indices 1
  bits : final.indices 4500=initial.indices 4500
  X_pointer : final.indices 113610=initial.indices 15
  Y_pointer : final.indices 113611=initial.indices 16
  transpose_pointer : final.indices 113612=transposeBase (initial.indices 0) (initial.indices 31)
  alpha_pointer : final.indices 15=alphaBase (initial.indices 0) (initial.indices 31)
  beta_pointer : final.indices 16=betaBase (initial.indices 0) (initial.indices 31)
  pairing_pointer : final.indices 17=pairingBase (initial.indices 0) (initial.indices 31)
  frontier : final.indices 31=finalEnd (initial.indices 0) (initial.indices 31)
  values : ∀ i : Fin (initial.indices 0),
    readComplex final.memory (final.indices 15) i.val=(columnSquare initial i:ℂ) ∧
    readComplex final.memory (final.indices 16) i.val=(rowSquare initial i:ℂ) ∧
    readComplex final.memory (final.indices 17) i.val=pairing initial i ∧
    0 ≤ columnSquare initial i ∧ 0 ≤ rowSquare initial i
  transpose : ∀ i j : Fin (initial.indices 0),
    readComplex final.memory (final.indices 113612) (initial.indices 0*i.val+j.val)=
      readComplex initial.memory (initial.indices 15) (initial.indices 0*j.val+i.val)
  metadata : ∀ i,18 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i
  indices : ∀ i,47200 ≤ i → (i<59000 ∨ 59106 ≤ i) → (i<113600 ∨ 113700 ≤ i) →
    final.indices i=initial.indices i
  registers : ∀ i,67 ≤ i → final.registers i=initial.registers i
  memory : ∀ a : ℕ,a < initial.indices 31 ∨ final.indices 31 ≤ a → final.memory a=initial.memory a

end NLALocalIterationCandidateStatisticsData
end
