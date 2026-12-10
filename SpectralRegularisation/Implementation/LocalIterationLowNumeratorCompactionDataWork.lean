module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionProgramWork
public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSDataWork

@[expose] public section

/-! Internal actual-scan invariant. The ordered active embedding is a
proof-side output constructed from actual branch/copy executions, never a
runtime index array, supplied rank or successful trace. The source snapshot
is the state actually produced by padded GS and the H-adjoint stage. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionData
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLALocalIterationLowNumeratorCore NLALocalIterationLowNumeratorLayout
open NLALocalIterationLowNumeratorFactorization

def sourceFlag (original input : MachineState) (k : Fin (original.indices 1)) : ℝ :=
  input.memory (NLALocalIterationLowNumeratorLayout.norms (original.indices 0) (original.indices 1) (original.indices 31)+k.val)

structure Cache (original : MachineState) (j q : ℕ) (s : MachineState) : Prop extends
    Core original (original.indices 1) q s where
  scan : s.indices 119140=j

def Copied (original input current : MachineState) (j q : ℕ) : Prop :=
  ∃ f : Fin q → Fin (original.indices 1),Function.Injective f ∧
    (∀ a b : Fin q,a.val < b.val → (f a).val < (f b).val) ∧
    (∀ t : Fin q,(f t).val < j) ∧
    (∀ t : Fin q,0 < sourceFlag original input (f t)) ∧
    (∀ k : Fin (original.indices 1),k.val < j → 0 < sourceFlag original input k → ∃ t : Fin q,f t=k) ∧
    (∀ t : Fin q,∀ i : Fin (original.indices 0),readComplex current.memory
      (compactBasisStar (original.indices 0) (original.indices 1) (original.indices 31)) (t.val*original.indices 0+i.val)=
        readComplex input.memory (basisStar (original.indices 0) (original.indices 1) (original.indices 31)) ((f t).val*original.indices 0+i.val)) ∧
    (∀ t : Fin q,∀ k : Fin (original.indices 1),readComplex current.memory
      (compactCoefficients (original.indices 0) (original.indices 1) (original.indices 31)) (t.val*original.indices 1+k.val)=
        readComplex input.memory (coefficientPlain (original.indices 0) (original.indices 1) (original.indices 31)) ((f t).val*original.indices 1+k.val)) ∧
    (∀ t : Fin q,current.memory
      (compactNorms (original.indices 0) (original.indices 1) (original.indices 31)+t.val)=sourceFlag original input (f t))

structure Prefix (original input : MachineState) (j q : ℕ) (s : MachineState) : Prop where
  cache : Cache original j q s
  processed_le : j <= original.indices 1
  active_le : q <= j
  copied : Copied original input s j q
  source : ∀ a,a < compactBasisStar (original.indices 0) (original.indices 1) (original.indices 31) → s.memory a=input.memory a
  memory : ∀ a,a < original.indices 31 ∨ factorEnd original <= a → s.memory a=input.memory a
  indices : ∀ i,Outside i → s.indices i=input.indices i
  registers : ∀ i,83 <= i → s.registers i=input.registers i

end NLALocalIterationLowNumeratorCompactionData
end
