module

public import SpectralRegularisation.Implementation.RootAssemblyQRObservedTriangularBoundsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentTriangularColumnNormWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentRestrictedGramMagnitudeWork
public import SpectralRegularisation.Implementation.RootAssemblyRRowsFromDenseBanksWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential NLARootMixedQR
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLAIndividualReferenceSelector
  NLARootBatch.TriangularPreparation
open scoped Matrix.Norms.L2Operator InnerProduct
theorem observed_true_gram_bounds {p:Parameters} {A base:CMatrix p.n} {k:ℕ} {s ready f:MachineState}
    (obs:RoundObservation p A base k s ready f) (flag:f.indices 114016=2) (side:Bool) (Q R:CMatrix p.n) (d:ℕ):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let bits:=fun i=>2^orderedLevel levels i
    let x:=fun i=>observedSource side (physicalX p.n s) (physicalW p.n s) (sortedPermutation levels i)
    QRPrefix le_rfl x bits Q R → ∀ i j:Fin (p.n-d),
      ‖((tailMatrix d p.n (extendR R))ᴴ*tailMatrix d p.n (extendR R)) i j‖≤16:=by
  intro levels bits x cert
  obtain ⟨_,budget,_⟩:=sorted_rate_inputs obs flag
  have col:=triangular_column_norm_of_prefix (by have:=p.order;omega) bits (fun i=>Nat.one_le_pow _ _ (by decide)) budget
    (fun j=>(observed_source_norm obs side (sortedPermutation levels j)).2) cert
  exact restricted_gram_bound R (extendR R) (fun i j=>by simp [extendR,i.isLt,j.isLt]) col
end NLARootBatch.MomentConstruction
end
