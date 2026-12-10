module

public import SpectralRegularisation.Implementation.RootBatchMomentSingletonRowExecutionWork
public import SpectralRegularisation.Implementation.RootBatchMomentDotMemoryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation
structure SingletonRowsPrefix {k : ℕ} (xs : List (Fin k)) (a : MachineState) (j : ℕ) (s : MachineState) : Prop where
  count : s.indices 192500=j
  indices : ∀ z,singletonRowIndexPrivate (some z)=false → s.indices z=a.indices z
  registers : ∀ z,singletonRowRealPrivate (some z)=false → s.registers z=a.registers z
  done : ∀ i : Fin xs.length,i.val<j →
    NLAPolynomialDegree.readComplex s.memory (singletonLabelMomentAddress a xs[i.val].val) 0=
      (a.registers 192520:ℂ)*NLAPolynomialDegree.readComplex a.memory (coarseMomentProductBase a) i.val
  unchanged : ∀ x,(∀ i : Fin xs.length,i.val<j →
    x≠singletonLabelMomentAddress a xs[i.val].val ∧ x≠singletonLabelMomentAddress a xs[i.val].val+1) → s.memory x=a.memory x
theorem singleton_label_addresses_separated (a : MachineState) (i j : ℕ)
    (positive : 0<a.indices 192101) (less : i<j) :
    singletonLabelMomentAddress a i+2≤singletonLabelMomentAddress a j := by
  unfold singletonLabelMomentAddress
  have strict:=Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left less (a.indices 192104)) positive
  omega
theorem SingletonRowsPrefix.frozen {k j : ℕ} {xs : List (Fin k)} {a s : MachineState}
    (inv : SingletonRowsPrefix xs a j s) :
    ∀ x,x<a.indices 192100 → s.memory x=a.memory x := by
  intro x low
  apply inv.unchanged x
  intro i _
  have lower : a.indices 192100≤singletonLabelMomentAddress a xs[i.val].val:=Nat.le_add_right _ _
  constructor <;>omega
theorem SingletonRowsPrefix.coarse {k j : ℕ} {xs : List (Fin k)} {a s : MachineState}
    (inv : SingletonRowsPrefix xs a j s) : coarseMomentFeatureId s=coarseMomentFeatureId a := by
  simp only [coarseMomentFeatureId,inv.indices 192400 (by decide +kernel),
    inv.indices 192407 (by decide +kernel),inv.indices 192401 (by decide +kernel),
    inv.indices 192408 (by decide +kernel),inv.indices 192405 (by decide +kernel)]
theorem SingletonRowsPrefix.product {k j : ℕ} {xs : List (Fin k)} {a s : MachineState}
    (inv : SingletonRowsPrefix xs a j s) : coarseMomentProductBase s=coarseMomentProductBase a := by
  simp only [coarseMomentProductBase,inv.coarse,inv.indices 192200 (by decide +kernel),
    inv.indices 192201 (by decide +kernel),inv.indices 192408 (by decide +kernel),
    inv.indices 192402 (by decide +kernel),inv.indices 192403 (by decide +kernel)]
theorem SingletonRowsPrefix.address {k j : ℕ} {xs : List (Fin k)} {a s : MachineState}
    (inv : SingletonRowsPrefix xs a j s) (label : ℕ) :
    singletonLabelMomentAddress s label=singletonLabelMomentAddress a label := by
  simp only [singletonLabelMomentAddress,inv.coarse,inv.indices 192100 (by decide +kernel),
    inv.indices 192101 (by decide +kernel),inv.indices 192104 (by decide +kernel)]
#print axioms singleton_label_addresses_separated
#print axioms SingletonRowsPrefix.frozen
#print axioms SingletonRowsPrefix.coarse
#print axioms SingletonRowsPrefix.product
#print axioms SingletonRowsPrefix.address
end NLARootBatch.MomentConstruction
end
