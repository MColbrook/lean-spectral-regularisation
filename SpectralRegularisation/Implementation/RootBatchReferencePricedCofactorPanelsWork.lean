module

public import SpectralRegularisation.Implementation.RootBatchReferenceStoredCofactorPanelsWork
public import SpectralRegularisation.Implementation.RootBatchReferencePricedReachedPanelsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.ReferenceTransport
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.ReferencePrecision
  NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootIndividualReference NLARootLocalStagePotential
  NLAIndividualReferenceSelector NLARootBatch.TriangularPreparation NLARootBatch.FinalQ NLARootMixedQR NLANodewiseQuotient
open scoped Matrix.Norms.L2Operator

open NLARootBatch.ReferenceStarter NLARootGeneralCandidate

theorem priced_panels_of_stored_cofactors {p:Parameters} {A base:CMatrix p.n} {k r l G m:ℕ} {orig ready selected out a:MachineState}
    (obs:RoundObservation p A base k orig ready selected) (flag:selected.indices 114016=2)
    (D:SourceData p.n r l) (values:D.eigenvals=physicalValues p.n orig)
    (X:D.X₀=physicalX p.n orig) (W:D.W₀=physicalW p.n orig)
    (source:ReachedGroupSources (p:=p) D G ready out) (ends:∀ side,tailAddress side out+21≤out.indices 183049)
    (z:Fin p.n→ℂ) (pick:Selected D z) (ids:Fin m→Fin p.n) (book:StoredCofactorBook D z pick ids a)
    (scene:RoutedSourcePanels (r:=r) (l:=l) z ids out a)
    (rad:∀ i,‖z (ids i)‖≤2) (nz:∀ i t,z (ids i)≠D.eigenvals t) :
    ∃ rows:Bool→ℕ→PaperRow p.n, (∀ side,FrozenSelectedPanel a side (rows side) m) ∧
      (∀ i:Fin m,Nonempty (RightSourceRow (rows false i.val) D (z (ids i)) (pick.rc (ids i)) (storedTargetScale a false i)) ∧
        Nonempty (LeftSourceRow (rows true i.val) D (z (ids i)) (pick.lr (ids i)) (storedTargetScale a true i))) ∧
      ∀ side,rowCostPrefix (rows side) (numeratorWidth side r l) m≤m*(selectedRowPrice p.n p.L (finalBits p.n) (numeratorWidth side r l) (a.indices 177027)+2) :=by
  refine priced_selected_panels_from_reached_groups obs flag D values X W source ends a scene.dim book.amount
    (fun i=>z (ids i)) (fun i=>pick.rc (ids i)) (fun i=>pick.lr (ids i)) (fun side i=>storedTargetScale a side i)
    rad nz (fun side i=>(book.scale side i).2.1) (fun side i=>(book.scale side i).2.2.1)
    scene.old scene.source scene.safe scene.room scene.queries scene.node scene.dir scene.count ?_ scene.compact ?_
  · intro side;cases side
    · exact book.rightWidth
    · exact book.leftWidth
  · intro side i;exact (cofactor_book_read book side i).2.2
end NLARootBatch.ReferenceTransport
end
