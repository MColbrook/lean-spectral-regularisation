module

public import SpectralRegularisation.Implementation.RootBatchRankWitnessesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 85000
set_option maxHeartbeats 3200000
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision
 NLARootBatch.PrecisionGroups NLARootBatch.MomentConstruction NLAIndividualReferenceSelector NLARootIndividualReference NLARootLocalStagePotential
 NLARootBatch.OccupiedGroups NLARootBatch.GroupDriver NLAResolventTrueVectors NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.FinalQ NLARootBatch.FactoredPerturbation
open scoped Matrix.Norms.L2Operator
open NLARootBatch.ExactHead NLARootBatch.TriangularPreparation
open NLARootBatch.Pairing NLARootBatch.Gather NLARootGeneralCandidate NLARootBatch.ExactHead
open NLAFFTClientCauchyDenseTailData NLAResolventVectorAccuracy
open NLARootBatch.RankStorage
open NLARootBatch.MomentGeometry NLARootBatch.LocalTarget NLARootMixedQR NLALocalIterationMixedMomentExecutionData NLARootBatch.MomentEmbed
open NLARootBatch.ActualTrial NLARootBatch.Proxy NLARootBatch.Packed NLARootBatch.Log.Correction NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator
namespace ObservedBatch
variable {p:Parameters}{A base:CMatrix p.n}{j k:ℕ}{initial a:MachineState}{b:ObservedBatch p A base j initial}
theorem Entry.at_pc (e:b.Entry k a)(pc:ℕ):b.Entry k {a with pc:=pc}:=by
  let f:MachineState:={a with pc:=pc}
  have mem:StaticRankMemory (orderedLevel b.levels) b.logBase b.limit a f:=⟨fun _ _=>rfl,fun _ _ _=>rfl,fun _ _ _=>rfl,fun _ _ _ _=>rfl⟩
  exact ⟨e.libraries.transport le_rfl mem (fun _ _=>rfl) (fun _ _=>⟨rfl,rfl⟩),
    e.log.progress le_rfl (fun _ _=>rfl) (fun _ _=>rfl),⟨e.bases.right,e.bases.left,e.bases.nodes⟩,e.ledger,e.proxy,e.first,
    e.radius,e.delta,e.mesh,e.threshold,e.cap,e.frontier,e.reset⟩

def Scored.at_pc (r:b.Scored k a)(pc:ℕ):b.Scored k {a with pc:=pc}:=by
  let f:MachineState:={a with pc:=pc}
  have tc:=r.tests
  have count:TargetCountWords r.source r.nodes r.selected r.width r.moment f r.score:=
    ⟨tc.size,tc.oldNodes,tc.right,tc.left,tc.front,tc.count,tc.cap,tc.scoreLive,tc.threshold,tc.frame,tc.normWords,tc.scores⟩
  have e:=r.returnedExit
  have es:ExitSource (p:=p) r.source r.nodes r.selected b.levels (fun side=>if side then b.V else b.R)
     b.cut (r.groupState.indices 180013) (r.groupState.indices 31) k b.logBase f:=
    ⟨e.head.move le_rfl (fun _ _=>rfl) (fun _ _=>rfl),e.call.move (fun _ _=>rfl) le_rfl (fun _ _=>rfl),
      e.dimension,e.count,e.bankAddress,e.records,e.proxySpan,e.level,e.radius,e.delta⟩
  have bs:StoredMatrix (r.source.X₀*diagonal r.source.eigenvals*r.source.W₀) 120001 f:=⟨r.baseline.live,r.baseline.words⟩
  exact ⟨r.incoming,r.entry,r.r,r.l,r.source,r.nr,r.nl,r.sameX,r.sameW,r.samePoles,r.height,r.sameMatrix,
    r.nodes,r.selected,r.simple,r.matchedRoots,r.near,r.groupState,r.groups,r.tails,r.moment,r.width,r.measure,r.oldGroups,
    r.groupTop,r.directory,r.originalExit,r.log,r.bases,r.pencil,r.mem,r.growth,r.controls,r.readPorts,r.sameProxy,r.loggedProxy,
    r.score,count,r.frozen.after_prefix (b:=f) le_rfl (fun _ _=>rfl) rfl rfl rfl rfl,r.controlsAfterCount,r.countFrontier,es,bs,r.proxyAfterCount⟩

theorem Scored.measured_headers (r:b.Scored k a):a.indices 130802=k ∧ a.indices 107710=paperK p.n ∧ a.indices 107700=paperM p.n p.depth :=
  ⟨r.returnedExit.count,((r.controlsAfterCount 107710 (by decide)).1.trans (r.controls 107710 (by decide)).1).trans r.entry.cap,
    ((r.controlsAfterCount 107700 (by decide)).1.trans (r.controls 107700 (by decide)).1).trans r.entry.threshold⟩
end ObservedBatch
end NLARootBatch.ReferenceStarter
end
