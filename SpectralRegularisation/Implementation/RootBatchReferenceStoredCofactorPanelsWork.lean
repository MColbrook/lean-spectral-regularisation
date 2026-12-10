module

public import SpectralRegularisation.Implementation.RootBatchReferenceStoredCofactorReadWork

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

/-- The selected panel and the occupied source directories share one live
RAM state after the fixed common workspace and pointer setup. -/
structure RoutedSourcePanels {n r l m:ℕ} (z:Fin n→ℂ) (ids:Fin m→Fin n) (out a:MachineState):Prop where
  dim:a.indices 177003=n
  old:∀ t,t < out.indices 31 → a.memory t=out.memory t
  source:out.indices 31≤a.indices 177011
  safe:∀ side,a.indices 177011+2≤a.indices (directionPanel side)
  room:∀ side,panelOffset (a.indices (directionPanel side)) n m≤a.indices 177027
  queries:a.indices 177010+2*m≤a.indices 177011
  node:∀ i:Fin m,complexWord a.memory (a.indices 177010+2*i.val)=z (ids i)
  dir:∀ side,a.indices (sourcePort side 177012)=out.indices (descriptorArenaPort side)
  count:∀ side,a.indices (sourcePort side 177014)=out.indices 180012
  compact:∀ side,a.indices (sourcePort side 177018)+2*(m*numeratorWidth side r l)≤a.indices 177011

theorem panels_of_stored_cofactors {p:Parameters} {A base:CMatrix p.n} {k r l G m:ℕ} {orig ready selected out a:MachineState}
    (obs:RoundObservation p A base k orig ready selected) (flag:selected.indices 114016=2)
    (D:SourceData p.n r l) (values:D.eigenvals=physicalValues p.n orig)
    (X:D.X₀=physicalX p.n orig) (W:D.W₀=physicalW p.n orig)
    (source:ReachedGroupSources (p:=p) D G ready out) (ends:∀ side,tailAddress side out+21≤out.indices 183049)
    (z:Fin p.n→ℂ) (pick:Selected D z) (ids:Fin m→Fin p.n) (book:StoredCofactorBook D z pick ids a)
    (scene:RoutedSourcePanels (r:=r) (l:=l) z ids out a)
    (rad:∀ i,‖z (ids i)‖≤2) (nz:∀ i t,z (ids i)≠D.eigenvals t) :
    ∃ rows:Bool→ℕ→PaperRow p.n, (∀ side,FrozenSelectedPanel a side (rows side) m) ∧
      ∀ i:Fin m,Nonempty (RightSourceRow (rows false i.val) D (z (ids i)) (pick.rc (ids i)) (storedTargetScale a false i)) ∧
        Nonempty (LeftSourceRow (rows true i.val) D (z (ids i)) (pick.lr (ids i)) (storedTargetScale a true i)) :=by
  refine selected_panels_from_reached_groups obs flag D values X W source ends a scene.dim book.amount
    (fun i=>z (ids i)) (fun i=>pick.rc (ids i)) (fun i=>pick.lr (ids i)) (fun side i=>storedTargetScale a side i)
    rad nz (fun side i=>(book.scale side i).2.1) (fun side i=>(book.scale side i).2.2.1)
    scene.old scene.source scene.safe scene.room scene.queries scene.node scene.dir scene.count ?_ scene.compact ?_
  · intro side;cases side
    · exact book.rightWidth
    · exact book.leftWidth
  · intro side i;exact (cofactor_book_read book side i).2.2
end NLARootBatch.ReferenceTransport
end
