module

public import SpectralRegularisation.Implementation.RootBatchOriginalTargetExpansionNormWork
public import SpectralRegularisation.Implementation.RootBatchQRNormalizedCoordinateCapsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.PrecisionGroups NLARootMixedQR NLAIndividualReferenceSelector
  NLAResolventTrueVectors
open scoped Matrix.Norms.L2Operator
theorem observed_source_coordinate_bounds {p:Parameters} {A base:CMatrix p.n} {k r s:ℕ} {a ready chosen:MachineState}
    (obs:RoundObservation p A base k a ready chosen) (flag:chosen.indices 114016=2) (D:SourceData p.n r s)
    (X:D.X₀=physicalX p.n a) (W:D.W₀=physicalW p.n a) (z:ℂ) (j:Fin r) (l:Fin s)
    (P:ℝ) (pos:0<P) (side:Bool) (bounded:actualTargetNorm D z j l side/P≤2):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let e:=sortedPermutation levels
    let bits:=fun i=>2^orderedLevel levels i
    let c:=fun i=>targetSourceCoordinate side D z j l P (e i)
    let x:=fun i=>observedSource side D.X₀ D.W₀ (e i)
    (∀ i,‖c i‖≤2*groupScale (bits i)) ∧ ‖∑ i,c i • x i‖≤2:=by
  intro levels e bits c x
  have sig:‖∑ i,c i • x i‖≤2:=(physical_target_expansion side D z j l P pos e).trans_le bounded
  have dual:=observed_scaled_duals obs flag side
  let w:=fun i=>observedDual side (physicalX p.n a) (physicalW p.n a) (e i)
  have ok (i h:Fin p.n):w i (x h)=if i=h then 1 else 0:=by
    change w i (observedSource side D.X₀ D.W₀ _) = _
    rw [X,W];exact dual.2.1 i h
  have scale (i:Fin p.n):‖w i‖≤groupScale (bits i):=by simpa only [groupScale,Nat.cast_pow,Nat.cast_ofNat] using dual.2.2 i
  exact ⟨qr_coordinates_of_normalized_expansion x c w bits ok scale sig,sig⟩
end NLARootBatch.Packed
end
