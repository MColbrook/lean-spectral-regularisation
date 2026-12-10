module

public import SpectralRegularisation.Implementation.RootBatchReferenceObservedThinTotalPriceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedGroupCountWork
public import SpectralRegularisation.Implementation.RootBatchRecurrentNumeratorGatherPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLARootBatch.ReferencePrecision NLARootLocalStagePotential NLARootIndividualReference NLAIndividualReferenceSelector

def recurrentThinTariff (n L w : ℕ) :=
  23*n*w+106*n+4519*n*L+
    10000*(n*(w+1)^2+322*n*L*(w+1)+n*(Nat.clog 2 (322*n)+1))

/-- Reuse the actual sorted gather and thin preprocessing prices. Distinct
occupied levels, rather than the ambient dimension, count directory reads. -/
theorem recurrent_thin_total_price {p : Parameters} {A base : CMatrix p.n} {j r l : ℕ}
    {a ready s : MachineState} (obs : RoundObservation p A base j a ready s)
    (flag : s.indices 114016=2) (D : SourceData p.n r l)
    (matchW : D.W₀=physicalW p.n a) (left : Bool) :
    let levels:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel levels
    (∑ k∈Finset.range (groupCount lev),thinPriceAt D left levels k)≤
      recurrentThinTariff p.n p.L (numeratorWidth left r l) := by
  intro levels lev
  let w:=numeratorWidth left r l
  let rows:=fun g:Fin (groupCount lev)=>∑ i∈Finset.range (groupSize lev g),rowPriceAt D left levels (runStart lev g+i)
  have rowSum : (∑ g,rows g)≤23*p.n*w+106*p.n+4519*p.n*p.L:=by
    rw [show (∑ g,rows g)=∑ i : Fin p.n,rowPrice D left levels i from grouped_original_row_prices ..]
    exact recurrent_numerator_gather_price obs flag D matchW left
  have mass : (∑ g : Fin (groupCount lev),groupSize lev g*2^groupLevel lev g)≤322*p.n*p.L:=by
    rw [total_bit_precision,sorted_bit_mass]
    exact (observed_batch_precision obs flag).1
  have each (g : Fin (groupCount lev)) : thinGroupPrice D left levels g ≤
      rows g+10000*(groupSize lev g*(w+1)^2+groupSize lev g*2^groupLevel lev g*(w+1)+p.n) := by
    have cap:=height_le_dimension lev g
    have span:=height_run_start_size lev g
    exact group_preprocess_scalar _ _ _ _ _ _ (group_size_positive lev g)
      (show groupSize lev g≤p.n by omega) (directory_price_bound lev g)
  have total:=Finset.sum_le_sum (s:=Finset.univ) (fun g _=>each g)
  rw [←Fin.sum_univ_eq_sum_range (thinPriceAt D left levels) (groupCount lev)]
  rw [show (∑ g : Fin (groupCount lev),thinPriceAt D left levels g.val)=
      ∑ g : Fin (groupCount lev),thinGroupPrice D left levels g by
    apply Finset.sum_congr rfl
    intro g _
    rw [thinPriceAt,dif_pos g.isLt]]
  apply total.trans
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,total_size]
  have count:=observed_group_count obs flag
  have countCost:=Nat.mul_le_mul_right p.n count
  have massCost:=Nat.mul_le_mul_right (w+1) mass
  apply Nat.add_le_add rowSum
  apply Nat.mul_le_mul_left 10000
  change p.n*(w+1)^2+(∑ g : Fin (groupCount lev),groupSize lev g*2^groupLevel lev g)*(w+1)+
    groupCount lev*p.n ≤ p.n*(w+1)^2+322*p.n*p.L*(w+1)+p.n*(Nat.clog 2 (322*p.n)+1)
  change groupCount lev*p.n ≤ (Nat.clog 2 (322*p.n)+1)*p.n at countCost
  rw [Nat.mul_comm (Nat.clog 2 (322*p.n)+1) p.n] at countCost
  omega

#print axioms recurrent_thin_total_price
end NLARootBatch.ReferenceTransport
end
