module

public import SpectralRegularisation.Implementation.RootBatchBothThinSweepWorkspaceWork
public import SpectralRegularisation.Implementation.RootBatchPricedGenuineGroupRefreshWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential NLARootBatch.ReferencePrecision
 NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.Packed NLAIndividualReferenceSelector
 NLARootMixedQR NLARootBatch.TriangularPreparation NLARootBatch.OccupiedGroups NLARootBatch.GroupDriver NLARootBatch.FinalQ
 NLARootBatch.MomentConstruction NLAResolventTrueVectors
open scoped Matrix.Norms.L2Operator InnerProduct
theorem updated_group_sweeps_allocation {p:Parameters}{A base:CMatrix p.n}{j r l G k:ℕ}{c ready sel a:MachineState}
    (obs:RoundObservation p A base j c ready sel)(flag:sel.indices 114016=2)(D:SourceData p.n r l)(mw:D.W₀=physicalW p.n c)
    (rbound:numeratorWidth false r l≤k+1)(lbound:numeratorWidth true r l≤k+1)(rs:r≤p.n)(ls:l≤p.n)(pc:a.pc=0)(Q R U V:CMatrix p.n)(q:Bool→ℕ→ℕ)(raw:Bool→ℕ→ℕ→ℂ):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel levels
    let N:=groupCount lev
    ReferenceFactorDirectory levels D.X₀ D.W₀ a Q R U V q raw →
    SourceView p.n levels D.X₀ D.W₀ D.eigenvals (a.indices 180013) a →
    SignGroupDirectory lev a → NumeratorInputs D G a → G≤a.indices 183040 →
    ∀{t f},execute bothThinSweeps t a=some f → Halted bothThinSweeps f →
      f.indices 31≤a.indices 31+2*(N*(200*(p.n+1)^2)):=by
  intro levels lev N keep view dir num gl t f go halt
  have count:a.indices 180012=N:=keep.count
  have order:a.indices 183040+21*N≤a.indices 183041:=by have h:=keep.separated;omega
  have ll:=keep.tailLives true
  change a.indices 183041+21*a.indices 180012+21≤a.indices 183049 at ll
  have left:a.indices 183041+21*N≤a.indices 183049:=by omega
  have ng:N≤p.n:=count_le_dimension lev
  have baseOrder:a.indices 180013+5*N≤a.indices 183040:=by have h:=keep.metadata;omega
  have small:a.indices 180013≤a.indices 183040:=by omega
  exact both_updated_thin_workspace obs flag D mw a pc rs ls keep.dimension count small gl baseOrder order left keep.frontier view num dir.rows go halt
end NLARootBatch.ReferenceStarter
end
