module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorPriceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedGroupCountWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups
open scoped BigOperators Matrix.Norms.L2Operator
/-- This is the numerator gather price. The program gathers only its own width per original row. -/
theorem recurrent_numerator_gather_price {p:Parameters} {A base:CMatrix p.n} {j r l:ℕ} {a ready f:MachineState}
    (obs:RoundObservation p A base j a ready f) (flag:f.indices 114016=2) (D:SourceData p.n r l) (matchW:D.W₀=physicalW p.n a) (left:Bool):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    (∑ i:Fin p.n,rowPrice D left levels i)≤23*p.n*numeratorWidth left r l+106*p.n+4519*p.n*p.L:=by
  intro levels
  let perm:=sortedPermutation levels
  let bits:Fin p.n→ℕ:=fun i=>recordBits p.L (weight ready i)
  have mass:(∑ i:Fin p.n,bits (perm i))≤322*p.n*p.L:=by
    rw [Equiv.sum_comp perm bits];exact (observed_batch_precision obs flag).1
  have cap (i:Fin p.n):rowPrice D left levels i≤23*numeratorWidth left r l+106+11*p.L+14*bits (perm i):=by
    have scale:NLARootRealDyadicCount.ceiling (rowLength (physicalW p.n a) (perm i))≤bits (perm i):=(scale_exponents_total obs flag).1 _
    have label:Nat.clog 2 ((perm i).val+1)≤p.L:=by
      apply (Nat.clog_mono_right 2 (show (perm i).val+1≤2*p.n by have lim:=(perm i).isLt;omega)).trans (level_floors p).2.1
    have b:=field_decode_width (bits (perm i))
    unfold rowPrice;rw [matchW]
    change 23*numeratorWidth left r l+106+3*NLARootRealDyadicCount.ceiling (rowLength (physicalW p.n a) (perm i))+
      11*(Nat.clog 2 ((perm i).val+1)+Nat.clog 2 (bits (perm i)+1))≤_
    omega
  apply (Finset.sum_le_sum (fun i _=>cap i)).trans
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc _ ≤ p.n*(23*numeratorWidth left r l+106+11*p.L)+14*(322*p.n*p.L):=by gcongr <;> simp
       _ = _:=by ring
end NLARootBatch.ReferenceTransport
end
