module

public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalHighCutoffWork
public import SpectralRegularisation.Implementation.RootBatchReferenceLowSourceSeparationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.ReferencePrecision
  NLARootBatch.ReferenceTransport NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector
  NLARootBatch.OccupiedGroups NLARootBatch.PrecisionGroups
open scoped Matrix.Norms.L2Operator

def lowSuffix {n:ℕ} (level:Fin n→ℕ) (τ:ℕ):Fin (n-highCount level τ) ↪ Fin n where
  toFun i:=⟨highCount level τ+i.val,by have bound:=high_count_le level τ;omega⟩
  inj' :=by intro i j eq;apply Fin.ext;have v:=congrArg Fin.val eq;change highCount level τ+i.val=highCount level τ+j.val at v;omega

theorem observed_low_suffix_geometry {p:Parameters} {A base:CMatrix p.n} {k r l:ℕ} {b ready selected:MachineState}
    (obs:RoundObservation p A base k b ready selected) (flag:selected.indices 114016=2)
    (D:SourceData p.n r l) (values:D.eigenvals=physicalValues p.n b) (side:Bool) (τ:ℕ):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let level:=orderedLevel levels
    let label:=(lowSuffix level τ).trans (sortedPermutation levels).toEmbedding
    (∀ i,recordBits p.L (weight ready (label i))≤τ) ∧ (∀ i,‖sourcePole side D (label i)‖≤2) ∧
    ∀ i j,i≠j → ((2:ℝ)^τ)⁻¹≤‖sourcePole side D (label i)-sourcePole side D (label j)‖:=by
  intro levels level label
  have bound(i):recordBits p.L (weight ready (label i))≤τ:=by
    apply Nat.le_of_not_gt
    change ¬ τ<2^(level ((lowSuffix level τ) i))
    rw [←high_labels_are_prefix level τ (ordered_level_antitone levels)]
    change ¬highCount level τ+i.val<highCount level τ;omega
  exact ⟨bound,low_source_disk_separation obs flag D values side label bound⟩
end NLARootBatch.MomentGeometry
end
