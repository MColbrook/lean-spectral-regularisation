module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorCursorWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedColumnTariffWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups
  NLARootIndividualReference NLARootLocalStagePotential NLARootBatch.ReferencePrecision NLAIndividualReferenceSelector

/-- Aggregate cost of the real source-row copies and dyadic scaling across
the complete reference permutation. Width is the side's rectangular rank. -/
theorem numerator_tariff_sum {p : Parameters} {A base : CMatrix p.n} {j r l : ℕ} {a ready s : MachineState}
    (obs : RoundObservation p A base j a ready s) (flag : s.indices 114016=2)
    (D : SourceData p.n r l) (matchW : D.W₀=physicalW p.n a) (left : Bool) :
    let levels:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    (∑ i : Fin p.n,rowPrice D left levels i)≤23*p.n*numeratorWidth left r l+
      136*p.n+94*p.n^2+4508*p.n*p.L := by
  intro levels
  let width:=numeratorWidth left r l
  let v (i : Fin p.n) := (136+83*p.n+3*NLARootRealDyadicCount.ceiling
    (rowLength (physicalW p.n a) (sortedPermutation levels i))+
    11*(Nat.clog 2 ((sortedPermutation levels i).val+1)+Nat.clog 2 (2^orderedLevel levels i+1)))
  have own (i : Fin p.n) : rowPrice D left levels i≤23*width+v i:=by
    unfold rowPrice v;rw [matchW];dsimp only [width];omega
  apply (Finset.sum_le_sum (fun i _=>own i)).trans
  rw [Finset.sum_add_distrib]
  have old : (∑ i : Fin p.n,v i)≤136*p.n+94*p.n^2+4508*p.n*p.L:=source_column_tariff_sum obs flag
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ ≤ p.n*(23*width)+(136*p.n+94*p.n^2+4508*p.n*p.L):=Nat.add_le_add_left old _
    _ = _ :=by dsimp only [width];ring
end NLARootBatch.ReferenceTransport
end
