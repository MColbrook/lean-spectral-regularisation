module

public import SpectralRegularisation.Implementation.RootBatchReferenceScaleMassWork
public import SpectralRegularisation.Implementation.RootBatchSortedPrecisionFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups
open scoped BigOperators Matrix.Norms.L2Operator

theorem field_decode_width (k:ℕ) : Nat.clog 2 (k+1)≤k := by
  apply Nat.clog_le_of_le_pow
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

/-- Sum of the actual published per-column tariffs over the full sorted
permutation. Each original label contributes its scalar precision budget once. -/
theorem source_column_tariff_sum {p:Parameters} {A base:CMatrix p.n} {j:ℕ}
    {b ready f:MachineState} (obs:RoundObservation p A base j b ready f) (flag:f.indices 114016=2) :
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let perm:=sortedPermutation levels
    (∑ i:Fin p.n,(136+83*p.n+3*NLARootRealDyadicCount.ceiling (rowLength (physicalW p.n b) (perm i))+
      11*(Nat.clog 2 ((perm i).val+1)+Nat.clog 2 (2^orderedLevel levels i+1)))) ≤
    136*p.n+94*p.n^2+4508*p.n*p.L := by
  intro levels perm
  let bits:Fin p.n→ℕ:=fun z=>recordBits p.L (weight ready z)
  have mass: (∑ i:Fin p.n,bits (perm i))≤322*p.n*p.L:=by
    rw [Equiv.sum_comp perm bits]
    exact (observed_batch_precision obs flag).1
  have bound (i:Fin p.n) : 136+83*p.n+3*NLARootRealDyadicCount.ceiling (rowLength (physicalW p.n b) (perm i))+
      11*(Nat.clog 2 ((perm i).val+1)+Nat.clog 2 (2^orderedLevel levels i+1))≤136+94*p.n+14*bits (perm i) := by
    have ex:= (scale_exponents_total obs flag).1 (perm i)
    change NLARootRealDyadicCount.ceiling (rowLength (physicalW p.n b) (perm i))≤bits (perm i) at ex
    have one:=field_decode_width (perm i).val
    have two:=field_decode_width (bits (perm i))
    have fin:=(perm i).isLt
    change 136+83*p.n+3*NLARootRealDyadicCount.ceiling (rowLength (physicalW p.n b) (perm i))+
      11*(Nat.clog 2 ((perm i).val+1)+Nat.clog 2 (bits (perm i)+1))≤_
    omega
  apply (Finset.sum_le_sum (fun i _=>bound i)).trans
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ ≤ p.n*(136+94*p.n)+14*(322*p.n*p.L) := by gcongr <;> simp
    _ = _ := by ring
end NLARootBatch.ReferenceTransport
end
