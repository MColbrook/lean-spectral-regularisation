module

public import SpectralRegularisation.Implementation.RootBatchObservedTargetCoordinateBoundsWork
public import SpectralRegularisation.Implementation.RootBatchTargetSourceQuotientWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootMixedQR
  NLAIndividualReferenceSelector NLAResolventTrueVectors
open scoped Matrix.Norms.L2Operator
theorem actual_original_rows_for_groups {p:Parameters} {A base:CMatrix p.n} {k r s:ℕ} {orig ready chosen:MachineState}
    (obs:RoundObservation p A base k orig ready chosen) (flag:chosen.indices 114016=2) (D:SourceData p.n r s)
    (X:D.X₀=physicalX p.n orig) (W:D.W₀=physicalW p.n orig) (side:Bool) (z:ℂ) (j:Fin r) (l:Fin s) (P:ℝ)
    (pos:0<P) (bounded:actualTargetNorm D z j l side/P≤2) (a:MachineState)
    (comp:∀ h<numeratorWidth side r s,compactValue a side h=orientedAdjugateWord side D z j l h/(P:ℂ)):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let e:=sortedPermutation levels
    let bits:=fun i=>2^orderedLevel levels i
    let y:=fun i=>targetSourceCoordinate side D z j l P (e i)
    let x:=fun i=>observedSource side D.X₀ D.W₀ (e i)
    (∀ i:Fin p.n,(∑ t∈Finset.range (numeratorWidth side r s),scaledNumeratorEntry side D (e i) t*compactValue a side t)/
      (orientedPole side z-sourcePole side D (e i))=y i) ∧ (∀ i,‖y i‖≤2*groupScale (bits i)) ∧ ‖∑ i,y i • x i‖≤2:=by
  intro levels e bits y x
  exact ⟨fun i=>source_quotient_of_actual_compact D side z j l P a comp (e i),observed_source_coordinate_bounds obs flag D X W z j l P pos side bounded⟩
end NLARootBatch.Packed
end
