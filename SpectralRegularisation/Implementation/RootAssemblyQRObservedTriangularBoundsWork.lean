module

public import SpectralRegularisation.Implementation.RootAssemblyQRActualTriangularBoundsWork
public import SpectralRegularisation.Implementation.RootAssemblyQRObservedColumnInputsWork
public import SpectralRegularisation.Implementation.RootAssemblyQRSortedRatesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLAIndividualReferenceSelector
open scoped Matrix.Norms.L2Operator InnerProduct
theorem observed_triangular_bounds {p : Parameters} {A base : CMatrix p.n} {k : ℕ} {s ready f : MachineState}
    (obs : RoundObservation p A base k s ready f) (flag : f.indices 114016=2) (left : Bool) (Q R : CMatrix p.n) :
    let levels := fun i : Fin p.n => recordLevel p.L (weight ready i)
    let bits := fun i => 2^orderedLevel levels i
    let x := fun i => observedSource left (physicalX p.n s) (physicalW p.n s) (sortedPermutation levels i)
    QRPrefix le_rfl x bits Q R → ∀ i j : Fin p.n, ‖R i j‖ ≤ 4 := by
  intro levels bits x cert
  obtain ⟨_,budget,_⟩ := sorted_rate_inputs obs flag
  apply triangular_entry_of_prefix (by have := p.order; omega) bits (fun i => Nat.one_le_pow _ _ (by decide)) budget _ cert
  exact fun j => (observed_source_norm obs left (sortedPermutation levels j)).2
end NLARootMixedQR
end
