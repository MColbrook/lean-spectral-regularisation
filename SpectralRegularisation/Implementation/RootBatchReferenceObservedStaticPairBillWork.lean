module

public import SpectralRegularisation.Implementation.RootBatchReferencePairedStaticTariffWork
public import SpectralRegularisation.Implementation.RootBatchReferenceAnchoredCheckpointSpatialWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision NLARootLocalStagePotential NLARootIndividualReference NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLAResolventTrueVectors NLARootBatch.Log.Pack
open scoped BigOperators

def staticPairCoefficient : ℕ := 16*(1000000000+100*staticCarry.length)+7*(safeSpatialGuards (183049::originalRankSpatialPorts)).length+12

theorem observed_static_pair_bill {p:Parameters} {A base:CMatrix p.n} {j d:ℕ} {a ready f:MachineState}
    (obs:RoundObservation p A base j a ready f) (flag:f.indices 114016=2) (D:SourceData p.n 1 1)
    (matchW:D.W₀=physicalW p.n a) (hd:d≤p.n):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let τ:=spatialCutoff p.n
    let cost:=fun side=>staticSideBudget p.n (p.n-d) (τ+14) (momentPackingBits p.n (momentPrecision τ p.n))
       (∑i∈Finset.range (p.n-d),rowPriceAt D side lv (d+i))+10
    11+(cost false+1+cost true)+7*(safeSpatialGuards (183049::originalRankSpatialPorts)).length≤
      staticPairCoefficient*p.n^2*(τ+14)*(p.L+1):=by
  intro lv τ cost
  have n1:1≤p.n:=by have:=p.order;omega
  have bound(side:Bool):cost side≤(1000000000+100*staticCarry.length)*(p.n+1)^2*(τ+15)*(p.L+1):=
    initial_side_tariff obs flag D matchW side hd (level_floors p).2.1 (actual_cutoff_linear p.n n1)
  exact paired_static_tariff p.n p.L τ _ _ _ _ n1 (bound false) (bound true)
end NLARootBatch.MomentGeometry
end
