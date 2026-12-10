module

public import SpectralRegularisation.Implementation.RootAssemblyQRObservedColumnInputsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceScaleMassWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedTableFloorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLAIndividualReferenceSelector NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups
open scoped BigOperators Matrix.Norms.L2Operator

theorem sorted_rate_inputs {p:Parameters} {A base:CMatrix p.n} {k:ℕ} {s ready f:MachineState}
    (obs:RoundObservation p A base k s ready f) (flag:f.indices 114016=2):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let e:=sortedPermutation levels
    let b:=fun i=>2^orderedLevel levels i
    (∑ i,b i)≤322*p.n*p.L ∧ (∀ i,(2*p.n)^4≤2^(b i)) ∧
    (∀ i,136+83*p.n+3*NLARootRealDyadicCount.ceiling (rowLength (physicalW p.n s) (e i))+
      11*(Nat.clog 2 ((e i).val+1)+Nat.clog 2 (b i+1))≤150+100*p.n+20*b i):=by
  intro levels e b
  have id (i:Fin p.n):b i=recordBits p.L (weight ready (e i)):=rfl
  have bare:= (observed_batch_precision obs flag).1
  refine ⟨?_,?_,?_⟩
  · calc
      _ = ∑ i:Fin p.n,recordBits p.L (weight ready (e i)):=Finset.sum_congr rfl (fun i _=>id i)
      _ = ∑ i:Fin p.n,recordBits p.L (weight ready i):=Equiv.sum_comp e (fun i : Fin p.n =>recordBits p.L (weight ready i))
      _ ≤ _:=bare
  · exact fun i=>(observed_table_dimension_budget p ready i).2
  · intro i
    have norm:=(scale_exponents_total obs flag).1 (e i)
    rw [←id i] at norm
    have logIndex:Nat.clog 2 ((e i).val+1)≤(e i).val+1:=Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have logBits:Nat.clog 2 (b i+1)≤b i+1:=Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have hi:=(e i).isLt
    omega
end NLARootMixedQR
end
