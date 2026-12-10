module

public import SpectralRegularisation.Implementation.RootBatchWeightedQRRelativeErrorWork
public import SpectralRegularisation.Implementation.RootBatchMomentStrongQRPrecisionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLAIndividualReferenceSelector
  NLARootBatch.MomentConstruction NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator
theorem actual_sorted_gram_ppm {p:Parameters} (ready:MachineState) (Q R:CMatrix p.n):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let bits:=fun i=>2^orderedLevel lv i
    ∀ x:Fin p.n→EuclideanSpace ℂ (Fin p.n),QRPrefix le_rfl x bits Q R → ‖Qᴴ*Q-1‖≤1/1000000:=by
  intro lv bits x C
  have L:=(level_floors p).2.1
  apply strong_qr_gram_bound (by have:=p.order;omega) Q bits
  · intro i
    let j:=sortedPermutation lv i
    have wt:=(precision_bit_window p.L (weight ready j)).1
    change sharedBits p.L+weight ready j≤bits i at wt
    unfold sharedBits at wt
    omega
  · intro i j ij
    have e:=C.gram i j ij
    simpa [coefficientIndex,columnAccuracy,groupScale,one_div,inv_pow] using e
end NLARootMixedQR
end
