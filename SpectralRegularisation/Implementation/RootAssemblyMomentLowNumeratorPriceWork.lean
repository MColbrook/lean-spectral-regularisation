module

public import SpectralRegularisation.Implementation.RootBatchRecurrentNumeratorGatherPriceWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentLowNumeratorFactorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups
  NLARootBatch.ReferencePrecision NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector
open scoped BigOperators
theorem low_row_price {p:Parameters} {A base:CMatrix p.n} {j r l:ℕ} {a ready f:MachineState}
    (obs:RoundObservation p A base j a ready f) (flag:f.indices 114016=2) (D:SourceData p.n r l)
    (matchW:D.W₀=physicalW p.n a) (side:Bool) (d:ℕ) (hd:d≤p.n):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    (∑ j∈Finset.range (p.n-d),rowPriceAt D side levels (d+j))≤23*p.n*numeratorWidth side r l+106*p.n+4519*p.n*p.L:=by
  intro levels
  have all:=recurrent_numerator_gather_price obs flag D matchW side
  have sum:(∑ k∈Finset.range p.n,rowPriceAt D side levels k)=∑ i:Fin p.n,rowPrice D side levels i:=by
    rw [Finset.sum_range];apply Finset.sum_congr rfl
    intro i _;simp [rowPriceAt,i.isLt]
  have split:=Finset.sum_range_add (rowPriceAt D side levels) d (p.n-d)
  have eq:d+(p.n-d)=p.n:=by omega
  rw [eq,sum] at split
  calc
    _ ≤ (∑ k∈Finset.range d,rowPriceAt D side levels k) + (∑ k∈Finset.range (p.n-d),rowPriceAt D side levels (d+k)) := Nat.le_add_left _ _
    _ = ∑ i:Fin p.n,rowPrice D side levels i := split.symm
    _ ≤ _ := all
end NLARootBatch.MomentConstruction
end
