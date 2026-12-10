module

public import SpectralRegularisation.Implementation.RootBatchMomentSingletonBetaCodeWork
public import SpectralRegularisation.Implementation.RootBatchMomentColumnSeparationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation
def singletonCoarseFeatureBase (a : MachineState) :=
  (a.indices 192400*a.indices 192407+a.indices 192401)*a.indices 192408
def singletonBetaProductBase (a : MachineState) (b : ℕ) :=
  a.indices 192200+(singletonCoarseFeatureBase a+b)*a.indices 192201+
    2*a.indices 192408+6*a.indices 192402+4*a.indices 192403
def singletonBetaMomentAddress (a : MachineState) (b label : ℕ) :=
  a.indices 192100+2*((a.indices 192104+label)*a.indices 192101+(singletonCoarseFeatureBase a+b))
structure SingletonBetaPrefix {k : ℕ} (xs : List (Fin k)) (a : MachineState) (b : ℕ) (s : MachineState) : Prop where
  count : s.indices 192405=b
  indices : ∀ z,singletonBetaIndexPrivate (some z)=false → s.indices z=a.indices z
  registers : ∀ z,singletonRowRealPrivate (some z)=false → s.registers z=a.registers z
  done : ∀ beta,beta<b → ∀ i : Fin xs.length,
    NLAPolynomialDegree.readComplex s.memory (singletonBetaMomentAddress a beta xs[i.val].val) 0=
      (a.registers 192520:ℂ)*NLAPolynomialDegree.readComplex a.memory (singletonBetaProductBase a beta) i.val
  unchanged : ∀ x,(∀ beta,beta<b → ∀ i : Fin xs.length,
    x≠singletonBetaMomentAddress a beta xs[i.val].val ∧ x≠singletonBetaMomentAddress a beta xs[i.val].val+1) →
    s.memory x=a.memory x
theorem SingletonBetaPrefix.frozen {k b : ℕ} {xs : List (Fin k)} {a s : MachineState}
    (inv : SingletonBetaPrefix xs a b s) : ∀ x,x<a.indices 192100 → s.memory x=a.memory x := by
  intro x low
  apply inv.unchanged x
  intro beta _ i
  have lower : a.indices 192100≤singletonBetaMomentAddress a beta xs[i.val].val:=Nat.le_add_right _ _
  constructor <;>omega
theorem SingletonBetaPrefix.coarse {k b : ℕ} {xs : List (Fin k)} {a s : MachineState}
    (inv : SingletonBetaPrefix xs a b s) : coarseMomentFeatureId s=singletonCoarseFeatureBase a+b := by
  simp only [coarseMomentFeatureId,singletonCoarseFeatureBase,inv.count,
    inv.indices 192400 (by decide +kernel),inv.indices 192407 (by decide +kernel),
    inv.indices 192401 (by decide +kernel),inv.indices 192408 (by decide +kernel)]
theorem SingletonBetaPrefix.product {k b : ℕ} {xs : List (Fin k)} {a s : MachineState}
    (inv : SingletonBetaPrefix xs a b s) : coarseMomentProductBase s=singletonBetaProductBase a b := by
  simp only [coarseMomentProductBase,singletonBetaProductBase,inv.coarse,
    inv.indices 192200 (by decide +kernel),inv.indices 192201 (by decide +kernel),
    inv.indices 192408 (by decide +kernel),inv.indices 192402 (by decide +kernel),inv.indices 192403 (by decide +kernel)]
theorem SingletonBetaPrefix.address {k b : ℕ} {xs : List (Fin k)} {a s : MachineState}
    (inv : SingletonBetaPrefix xs a b s) (label : ℕ) :
    singletonLabelMomentAddress s label=singletonBetaMomentAddress a b label := by
  simp only [singletonLabelMomentAddress,singletonBetaMomentAddress,inv.coarse,
    inv.indices 192100 (by decide +kernel),inv.indices 192101 (by decide +kernel),inv.indices 192104 (by decide +kernel)]
#print axioms SingletonBetaPrefix.frozen
#print axioms SingletonBetaPrefix.coarse
#print axioms SingletonBetaPrefix.product
#print axioms SingletonBetaPrefix.address
end NLARootBatch.MomentConstruction
end
