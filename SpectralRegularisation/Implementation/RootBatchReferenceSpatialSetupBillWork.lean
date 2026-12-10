module

public import SpectralRegularisation.Implementation.RootBatchReferenceCheckpointForRankAndAtlasWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentLowNumeratorPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision NLARootBatch.PrecisionGroups NLARootLocalStagePotential NLARootIndividualReference NLAIndividualReferenceSelector NLAResolventTrueVectors NLARootBatch.Packed

theorem static_side_tariff (n k τ L g:ℕ) (n1:1≤n) (hk:k≤n)
    (logN:Nat.clog 2 (2*n)≤L) (cut:τ≤2*n)
    (row:g≤23*n+106*n+4519*n*L):
    staticSideBudget n k (τ+14) (momentPackingBits n (momentPrecision τ n)) g+10≤
      (1000000000+100*staticCarry.length)*(n+1)^2*(τ+15)*(L+1):=by
  have lg:Nat.clog 2 (k+1)≤L:=(Nat.clog_mono_right 2 (by omega : k+1≤2*n)).trans logN
  have lg0:Nat.clog 2 k≤L:=(Nat.clog_mono_right 2 (by omega : k≤2*n)).trans logN
  let bits:=4096*(2*n+L+64)+20*L+64
  have pb:momentPackingBits n (momentPrecision τ n)≤bits:=by
    change 4096*(τ+Nat.clog 2 (2*n)+64)+20*Nat.clog 2 (2*n)+64≤4096*(2*n+L+64)+20*L+64
    omega
  let path:=n*(28*(τ+14+1)+45)+16+1+(τ+14+1)*(200*(n+1)*(L+1)+14)+12
  let indexed:=n*(6562*(16*L+66)+25)+(n*6561)*(34+11*L)+11*n
  let level:=44*n+indexed+n*n*(85+22*L)+n*(118362+9*bits)
  have heapi:indexedLevelPrice k ≤ indexed:=by unfold indexedLevelPrice indexed;gcongr
  have pc:pathLevelClock k (τ+14)≤path:=by unfold pathLevelClock path;gcongr
  have st:spatialLevelTime k (momentPackingBits n (momentPrecision τ n))≤level:=by
    unfold spatialLevelTime level;gcongr
  let gathered:=23*n+106*n+4519*n*L
  calc
    _ ≤ (23+gathered)+1+(path+4*L+27+(τ+14+1)*(level+9))+7*staticCarry.length+1+
          ((23+gathered)+1+(path+4*L+6*(n+1)+38)+7*staticCarry.length)+10:=by
        unfold staticSideBudget;gcongr
    _ ≤ _:=by dsimp only [gathered,path,level,indexed,bits];ring_nf;omega

theorem initial_side_tariff {p:Parameters} {A base:CMatrix p.n} {j d:ℕ} {a ready f:MachineState}
    (obs:RoundObservation p A base j a ready f) (flag:f.indices 114016=2) (D:SourceData p.n 1 1)
    (matchW:D.W₀=physicalW p.n a) (side:Bool) (hd:d≤p.n)
    (logN:Nat.clog 2 (2*p.n)≤p.L) (cut:spatialCutoff p.n≤2*p.n):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let τ:=spatialCutoff p.n
    staticSideBudget p.n (p.n-d) (τ+14) (momentPackingBits p.n (momentPrecision τ p.n))
       (∑i∈Finset.range (p.n-d),rowPriceAt D side lv (d+i))+10≤
      (1000000000+100*staticCarry.length)*(p.n+1)^2*(τ+15)*(p.L+1):=by
  intro lv τ
  apply static_side_tariff _ _ _ _ _ (by have:=p.order;omega) (Nat.sub_le _ _) logN cut
  have row:=low_row_price obs flag D matchW side d hd
  cases side <;> simpa [numeratorWidth,lv] using row

end NLARootBatch.MomentGeometry
end
