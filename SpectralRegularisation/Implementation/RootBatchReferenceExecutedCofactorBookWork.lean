module

public import SpectralRegularisation.Implementation.RootBatchReferenceStoredCofactorPanelsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceExecutedSourcePanelsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.ReferenceTransport
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.ReferencePrecision
  NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootIndividualReference NLARootLocalStagePotential
  NLAIndividualReferenceSelector NLARootBatch.TriangularPreparation NLARootBatch.FinalQ NLARootMixedQR NLANodewiseQuotient
open scoped Matrix.Norms.L2Operator

open NLARootBatch.ReferenceStarter NLARootGeneralCandidate NLARootBatch.Gather NLAResolventVectorAccuracy

theorem execute_selected_cofactor_panels {p:Parameters} {A base:CMatrix p.n} {k r l G m:ℕ} {orig ready selected out a:MachineState}
    (obs:RoundObservation p A base k orig ready selected) (flag:selected.indices 114016=2)
    (D:SourceData p.n r l) (values:D.eigenvals=physicalValues p.n orig)
    (X:D.X₀=physicalX p.n orig) (W:D.W₀=physicalW p.n orig)
    (source:ReachedGroupSources (p:=p) D G ready out) (ends:∀ side,tailAddress side out+21≤out.indices 183049)
    (z:Fin p.n→ℂ) (pick:Selected D z) (ids:Fin m→Fin p.n) (book:StoredCofactorBook D z pick ids a)
    (scene:RoutedSourcePanels (r:=r) (l:=l) z ids out a)
    (rad:∀ i,‖z (ids i)‖≤2) (nz:∀ i t,z (ids i)≠D.eigenvals t)
    (pc:a.pc=0) (zero:a.indices 143010=0) (one:a.indices 176997=1)
    (active:a.indices (selectedPanel true)=a.indices (sourcePort true 177018))
    (separate:panelOffset (a.indices (directionPanel true)) p.n m≤a.indices (directionPanel false)) :
    ∃ t f, execute bothSelectedScans t a=some f ∧ Halted bothSelectedScans f ∧
      t≤m*(selectedRowPrice p.n p.L (finalBits p.n) (numeratorWidth true r l) (a.indices 177027)+2)+
        m*(selectedRowPrice p.n p.L (finalBits p.n) (numeratorWidth false r l) (a.indices 177027)+2)+7 ∧
      (∀ i:Fin m,‖panelVector p.n f false i-(((storedTargetScale a false i)⁻¹:ℝ):ℂ) • plainColumn (sourceRight D (z (ids i)) (pick.rc (ids i)))‖≤1/(10000*(p.n:ℝ)^4)) ∧
      (∀ i:Fin m,‖panelVector p.n f true i-(((storedTargetScale a true i)⁻¹:ℝ):ℂ) • rowVec (sourceLeft D (z (ids i)) (pick.lr (ids i)))‖≤1/(10000*(p.n:ℝ)^4)) ∧
      (∀ k,selectedPersistent k=true → k≠143010 → f.indices k=a.indices k) ∧ ∀ x,x<a.indices 177011 → f.memory x=a.memory x:=by
  refine execute_both_reached_source_panels obs flag D values X W source ends a scene.dim book.amount
    (fun i=>z (ids i)) (fun i=>pick.rc (ids i)) (fun i=>pick.lr (ids i)) (fun side i=>storedTargetScale a side i)
    rad nz (fun side i=>(book.scale side i).2.1) (fun side i=>(book.scale side i).2.2.1)
    scene.old scene.source scene.safe scene.room scene.queries scene.node scene.dir scene.count ?_ scene.compact ?_
    pc zero one active separate
  · intro side;cases side
    · exact book.rightWidth
    · exact book.leftWidth
  · intro side i;exact (cofactor_book_read book side i).2.2
end NLARootBatch.ReferenceTransport
end
