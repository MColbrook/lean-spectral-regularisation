module

public import SpectralRegularisation.Implementation.RootBatchStaticCheckpointDenseRIntervalsWork
public import SpectralRegularisation.Implementation.RootBatchRankSignInputsWithHeapWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2600000
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLARootBatch.Log NLARootBatch.ReferenceStarter
 NLARootLocalStagePotential NLAResolventTrueVectors NLARootIndividualReference NLARootBatch.ReferenceTransport NLARootTerminalContinuation
 NLARootBatch.MomentConstruction NLARootBatch.MomentGeometry NLARootBatch.ExactHead NLARootBatch.TriangularPreparation
open scoped Matrix.Norms.L2Operator
theorem signed_dense_r_intervals {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {p:Parameters}{A base X W:CMatrix p.n}{vals:Fin p.n→ℂ}{j ticks G:ℕ}{s orig:MachineState}
    (cp:IndividualCheckpoint p A base j s)(flag:s.indices 114016=2)
    (run:execute (originalStagedStaticBatch sch) ticks {s with pc:=0}=some orig)(halt:Halted (originalStagedStaticBatch sch) orig)
    (book:LoggedReference p 0 G X W vals orig):
    ∀side:Bool,recordBase p.n G (s.indices 107710+1)+4*(p.n*p.n)≤orig.indices (trianglePort side) ∧
      orig.indices (trianglePort side)+2*(p.n*p.n)≤orig.indices 183040:=by
  obtain ⟨ta,va,ua,ha,B,a,ready,sel,g,f,D,Q,R,U,V,M,ex,hf,_,_,_,_,_,_,_,_,_,_,_,_,_,_,trueBook,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,dr,dl,er,el⟩:=static_cache_staging_dense_r_intervals sch hq cp flag
  have eq:orig=f:=(execute_halted_trace_unique _ _ _ _ _ _ run ex halt hf).2
  subst f
  have bankEq:G=B:=book.records.symm.trans trueBook.records
  subst B
  intro side
  cases side
  · exact ⟨dr,er⟩
  · exact ⟨dl,el⟩
end NLARootBatch.Log.Pack
end
