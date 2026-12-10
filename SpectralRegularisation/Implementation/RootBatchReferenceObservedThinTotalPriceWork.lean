module

public import SpectralRegularisation.Implementation.RootBatchReferenceThinSweepStepWork
public import SpectralRegularisation.Implementation.RootBatchReferenceAllThinPriceScalarWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedBitsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLARootBatch.ReferencePrecision NLARootLocalStagePotential NLARootIndividualReference NLAIndividualReferenceSelector

/-- Sum the costs over the original labels and the actual observed precision
mass. Each occupied group is charged at its own bit count. -/
theorem observed_thin_total_price {p : Parameters} {A base : CMatrix p.n} {j r l : ℕ} {a ready s : MachineState}
    (obs : RoundObservation p A base j a ready s) (flag : s.indices 114016=2)
    (D : SourceData p.n r l) (matchW : D.W₀=physicalW p.n a) (left : Bool) :
    let levels:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel levels
    let w:=numeratorWidth left r l
    (∑ k∈Finset.range (groupCount lev),thinPriceAt D left levels k)≤
      23*p.n*w+136*p.n+94*p.n^2+4508*p.n*p.L+10000*(p.n*(w+1)^2+322*p.n*p.L*(w+1)+p.n^2) := by
  intro levels lev w
  let rows:=fun g:Fin (groupCount lev)=>∑ i∈Finset.range (groupSize lev g),rowPriceAt D left levels (runStart lev g+i)
  have rowSum : (∑ g,rows g)≤23*p.n*w+136*p.n+94*p.n^2+4508*p.n*p.L:=by
    rw [show (∑ g,rows g)=∑ i : Fin p.n,rowPrice D left levels i from grouped_original_row_prices ..]
    exact numerator_tariff_sum obs flag D matchW left
  have mass : (∑ g : Fin (groupCount lev),groupSize lev g*2^groupLevel lev g)≤322*p.n*p.L:=by
    rw [total_bit_precision,sorted_bit_mass];exact (observed_batch_precision obs flag).1
  have each (g : Fin (groupCount lev)) : thinGroupPrice D left levels g ≤
      rows g+10000*(groupSize lev g*(w+1)^2+groupSize lev g*2^groupLevel lev g*(w+1)+p.n) := by
    have cap:=height_le_dimension lev g
    have span:=height_run_start_size lev g
    exact group_preprocess_scalar _ _ _ _ _ _ (group_size_positive lev g) (show groupSize lev g≤p.n by omega) (directory_price_bound lev g)
  have total:=Finset.sum_le_sum (s:=Finset.univ) (fun g _=>each g)
  rw [←Fin.sum_univ_eq_sum_range (thinPriceAt D left levels) (groupCount lev)]
  rw [show (∑ g : Fin (groupCount lev),thinPriceAt D left levels g.val)=∑ g : Fin (groupCount lev),thinGroupPrice D left levels g by
    apply Finset.sum_congr rfl;intro g _;rw [thinPriceAt,dif_pos g.isLt]]
  apply total.trans
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,total_size]
  have count:=count_le_dimension lev
  have mn:=Nat.mul_le_mul_right p.n count
  have mb:=Nat.mul_le_mul_right (w+1) mass
  apply Nat.add_le_add rowSum
  apply Nat.mul_le_mul_left 10000
  change p.n*(w+1)^2+(∑ g : Fin (groupCount lev),groupSize lev g*2^groupLevel lev g)*(w+1)+(groupCount lev)*p.n ≤ _
  rw [pow_two p.n];omega
end NLARootBatch.ReferenceTransport
end
